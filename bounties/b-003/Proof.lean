import LeanBunker.Model.Trace

open LeanBunker.Model in
private def ApprovInv {T : Sorts} (o : Oracle T) (s : State T) : Prop :=
  ∀ i : Slot, s.approvals i = true → s.present i = true ∧ i.val < s.keyCount ∧
    ∃ σ : T.Sig, o.valid (s.keys i) s.nonce s.pendingHash σ = .ok true

open LeanBunker.Model in
private theorem approvInv_preserved {T : Sorts} (o : Oracle T) (s s' : State T)
    (i : Instr T) (hs : ApprovInv o s) (h : step o s i = .ok s') : ApprovInv o s' := by
  cases i with
  | addKey caller signs idx raw =>
    obtain ⟨_, _, _, hi, k, hk, hpres, _, hs'⟩ := step_addKey_ok h
    subst hs'
    intro j hj
    have hj' : s.approvals j = true := hj
    obtain ⟨hpj, hkj, σ, hσ⟩ := hs j hj'
    have hne : j ≠ ⟨idx, hi⟩ := by
      intro he
      subst he
      rw [hpj] at hpres
      cases hpres
    refine ⟨?_, hkj, σ, ?_⟩
    · show setBit s.present ⟨idx, hi⟩ j = true
      simp [setBit, hne, hpj]
    · show o.valid (setKey s.keys ⟨idx, hi⟩ k j) s.nonce s.pendingHash σ = .ok true
      simp [setKey, hne, hσ]
  | finalize caller signs =>
    obtain ⟨_, _, _, _, _, hs'⟩ := step_finalize_ok h
    subst hs'
    exact hs
  | propose hash idx σ =>
    obtain ⟨_, hi, hk, hp, hval, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨hpend, hhash, _, hs'⟩ | ⟨_, hs'⟩
    · subst hs'
      intro j hj
      by_cases hje : j = ⟨idx, hi⟩
      · subst hje
        exact ⟨hp, hk, σ, by rw [← hhash] at hval; exact hval⟩
      · have hj' : s.approvals j = true := by
          have : setBit s.approvals ⟨idx, hi⟩ j = true := hj
          simpa [setBit, hje] using this
        obtain ⟨hpj, hkj, τ, hτ⟩ := hs j hj'
        exact ⟨hpj, hkj, τ, hτ⟩
    · subst hs'
      intro j hj
      have hje : j = ⟨idx, hi⟩ := by
        have : onlyBit ⟨idx, hi⟩ j = true := hj
        simpa [onlyBit] using this
      subst hje
      exact ⟨hp, hk, σ, hval⟩
  | approve idx σ =>
    obtain ⟨_, _, hi, hk, hp, _, hval, hs'⟩ := step_approve_ok h
    subst hs'
    intro j hj
    by_cases hje : j = ⟨idx, hi⟩
    · subst hje
      exact ⟨hp, hk, σ, hval⟩
    · have hj' : s.approvals j = true := by
        have : setBit s.approvals ⟨idx, hi⟩ j = true := hj
        simpa [setBit, hje] using this
      exact hs j hj'
  | execute action ctx =>
    obtain ⟨_, _, _, _, _, hrun⟩ := step_execute_ok h
    obtain ⟨ks, t, _, hs'⟩ := runAction_ok hrun
    subst hs'
    intro j hj
    simp [noBits] at hj
  | executeWithSigs entries action ctx =>
    obtain ⟨_, _, _, _, _, hrun⟩ := step_executeWithSigs_ok h
    obtain ⟨ks, t, _, hs'⟩ := runAction_ok hrun
    subst hs'
    intro j hj
    simp [noBits] at hj

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨initializer, threshold, keyCount, zk, zh, s0, tr, hinit, hruns⟩ := hr
  have hinv0 : ApprovInv o s0 := by
    unfold init at hinit
    split at hinit
    · cases hinit
      intro i hi
      simp [noBits] at hi
    · cases hinit
  have hinv : ApprovInv o s := by
    rw [← hruns]
    exact runs_preserves (ApprovInv o) o (fun a b i ha hb => approvInv_preserved o a b i ha hb)
      tr s0 hinv0
  obtain ⟨_, _, hquorum, hsha, _, _⟩ := step_execute_ok h
  refine ⟨allSlots.filter (fun j => s.approvals j && s.present j &&
      decide (j.val < s.keyCount)), List.Pairwise.filter _ allSlots_nodup, hquorum, ?_⟩
  intro i hi
  rw [List.mem_filter] at hi
  have happ : s.approvals i = true := by
    have h2 := hi.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.1.1
  obtain ⟨hp, hk, σ, hσ⟩ := hinv i happ
  exact ⟨hp, hk, σ, by rw [hsha]; exact hσ⟩
