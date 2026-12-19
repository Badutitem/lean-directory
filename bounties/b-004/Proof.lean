import LeanMultisig.Model.StateMachine

open LeanMultisig.Model in
private theorem use_spec {sl sl' : SpendingLimit} {amt now : Nat}
    (h : spendingLimitUse sl amt now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
      (sl'.lastReset = sl.lastReset → sl'.remainingAmount + amt = sl.remainingAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hr : (sl.periodSeconds > 0 && now > sl.lastReset &&
      now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hr, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hr
    by_cases hgt : amt > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      refine ⟨Nat.le_add_right _ _, fun heq => ?_⟩
      have hper : 1 ≤ (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (by omega) hc.1
      have hmul : sl.periodSeconds ≤
          (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds := by
        calc sl.periodSeconds = 1 * sl.periodSeconds := (Nat.one_mul _).symm
          _ ≤ (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
            Nat.mul_le_mul_right _ hper
      simp only at heq
      omega
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : amt > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      exact ⟨Nat.le_refl _, fun _ => by simp only; omega⟩

open LeanMultisig.Model in
private theorem fold_mono (uses : List (Nat × Nat)) (sl sl' : SpendingLimit)
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl') :
    sl.lastReset ≤ sl'.lastReset := by
  induction uses generalizing sl with
  | nil => simp at h; cases h; exact Nat.le_refl _
  | cons u us ih =>
    rw [List.foldlM_cons] at h
    cases hm : spendingLimitUse sl u.1 u.2 with
    | error e => rw [hm] at h; cases h
    | ok sl1 =>
      rw [hm] at h
      change us.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl1 = .ok sl' at h
      exact Nat.le_trans (use_spec hm).1 (ih sl1 h)

open LeanMultisig.Model in
private theorem total_aux (uses : List (Nat × Nat)) (sl sl' : SpendingLimit)
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  induction uses generalizing sl with
  | nil => simp at h; cases h; simp
  | cons u us ih =>
    rw [List.foldlM_cons] at h
    cases hm : spendingLimitUse sl u.1 u.2 with
    | error e => rw [hm] at h; cases h
    | ok sl1 =>
      rw [hm] at h
      change us.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl1 = .ok sl' at h
      obtain ⟨hmono, hrem⟩ := use_spec hm
      have hmono2 := fold_mono us sl1 sl' h
      have hsame1 : sl'.lastReset = sl1.lastReset := by omega
      have ih' := ih sl1 h hsame1
      have hrem' := hrem (by omega)
      simp only [List.map_cons, List.sum_cons]
      omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount :=
  total_aux uses sl sl' h hsame
