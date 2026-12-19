import Postbasis.Policy

open Postbasis.Policy in
private theorem check_eq_zero_of_step {t : State} {a : Action} {f : Facts}
    (h : (step t a f).code = 0) : check t a f = 0 := by
  by_cases hc : check t a f = 0
  · exact hc
  · simp [step, hc] at h

open Postbasis.Policy in
private theorem authorized_of_check {t : State} {a : Action} {f : Facts}
    (hc : check t a f = 0) (hop6 : a.op ≠ 6) : checkAuthorized t a f = 0 := by
  have hv : validState t = true := by
    cases hv : validState t
    · simp [check, hv] at hc
    · rfl
  have hrange : ¬ (a.op = 0 ∨ 6 < a.op) := by
    intro hr
    simp [check, hv, hr] at hc
  have hn : t.nonce ≠ maxNonce := by
    intro hn
    simp [check, hv, hrange, hn] at hc
  unfold check at hc
  simp [hv, hrange, hn, hop6] at hc
  exact hc

open Postbasis.Policy in
private theorem amount_le_of_check {t : State} {a : Action} {f : Facts}
    (hc : check t a f = 0) (hop : a.op = 1) : a.amount ≤ t.balance := by
  have hc2 := authorized_of_check hc (by rw [hop]; decide)
  have hd : f.domain = true := by
    cases hd : f.domain
    · simp [checkAuthorized, hd] at hc2
    · rfl
  have hver : a.version = t.version := by
    by_cases h : a.version = t.version
    · exact h
    · simp [checkAuthorized, hd, h] at hc2
  have hnon : a.nonce = t.nonce := by
    by_cases h : a.nonce = t.nonce
    · exact h
    · simp [checkAuthorized, hd, hver, h] at hc2
  have hexp : ¬ (a.expires < a.slot ∨ a.expires > expiryLimit a.slot) := by
    intro h
    simp [checkAuthorized, hd, hver, hnon, h] at hc2
  have hsig : f.signature = true := by
    cases hs : f.signature
    · simp [checkAuthorized, hd, hver, hnon, hexp, hs] at hc2
    · rfl
  have hpend : t.pending ≠ 1 := by
    intro h
    simp [checkAuthorized, hd, hver, hnon, hexp, hsig, h, hop] at hc2
  have hfields : f.fields = true := by
    cases hf : f.fields
    · simp [checkAuthorized, hd, hver, hnon, hexp, hsig, hpend, hop, hf] at hc2
    · rfl
  have hdest : f.destination = true := by
    cases hf : f.destination
    · simp [checkAuthorized, hd, hver, hnon, hexp, hsig, hpend, hfields, hop, hf] at hc2
    · rfl
  by_cases hamt : a.amount = 0 ∨ a.amount > t.balance
  · simp [checkAuthorized, hd, hver, hnon, hexp, hsig, hpend, hfields, hdest, hop, hamt] at hc2
  · apply UInt64.le_iff_toNat_le.mpr
    have h2 : ¬ a.amount.toNat > t.balance.toNat := by
      intro hh
      exact hamt (Or.inr (UInt64.lt_iff_toNat_lt.mpr hh))
    omega

open Postbasis.Policy in
private theorem step_balance (t : State) (a : Action) (f : Facts) :
    (step t a f).state.balance.toNat +
        (if (step t a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
      t.balance.toNat := by
  by_cases hc : check t a f = 0
  · have hcode : (step t a f).code = 0 := by simp [step, hc, commit]
    by_cases hop : a.op = 1
    · have hle := amount_le_of_check hc hop
      have hbal : (step t a f).state.balance = t.balance - a.amount := by
        simp [step, hc, commit, hop]
      rw [hbal, UInt64.toNat_sub_of_le _ _ hle]
      simp only [hcode, hop, and_self, ↓reduceIte]
      have hle' : a.amount.toNat ≤ t.balance.toNat := UInt64.le_iff_toNat_le.mp hle
      omega
    · have hbal : (step t a f).state.balance = t.balance := by
        simp [step, hc, commit, hop]
      rw [hbal]
      simp [hop]
  · have hcode : (step t a f).code ≠ 0 := by simp [step, hc]
    have hstate : (step t a f).state = t := by simp [step, hc]
    rw [hstate]
    simp [hcode]

open Postbasis.Policy in
private theorem pending_only {t : State} {a : Action} {f : Facts}
    (hp : t.pending = 1) (h : (step t a f).code = 0) : a.op = 4 ∨ a.op = 6 := by
  by_cases hop6 : a.op = 6
  · exact Or.inr hop6
  · left
    have hc2 := authorized_of_check (check_eq_zero_of_step h) hop6
    have hd : f.domain = true := by
      cases hd : f.domain
      · simp [checkAuthorized, hd] at hc2
      · rfl
    have hver : a.version = t.version := by
      by_cases hh : a.version = t.version
      · exact hh
      · simp [checkAuthorized, hd, hh] at hc2
    have hnon : a.nonce = t.nonce := by
      by_cases hh : a.nonce = t.nonce
      · exact hh
      · simp [checkAuthorized, hd, hver, hh] at hc2
    have hexp : ¬ (a.expires < a.slot ∨ a.expires > expiryLimit a.slot) := by
      intro hh
      simp [checkAuthorized, hd, hver, hnon, hh] at hc2
    have hsig : f.signature = true := by
      cases hs : f.signature
      · simp [checkAuthorized, hd, hver, hnon, hexp, hs] at hc2
      · rfl
    by_cases hop4 : a.op = 4
    · exact hop4
    · simp [checkAuthorized, hd, hver, hnon, hexp, hsig, hp, hop4] at hc2

open Postbasis.Policy in
private theorem fold_balance (tr : List (Action × Facts)) (acc : State × Nat) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc
    r.1.balance.toNat + r.2 = acc.1.balance.toNat + acc.2 := by
  induction tr generalizing acc with
  | nil => simp
  | cons af tr ih =>
    simp only [List.foldl_cons]
    have hstep := step_balance acc.1 af.1 af.2
    have ih' := ih (acc :=
      ((step acc.1 af.1 af.2).state,
        acc.2 + (if (step acc.1 af.1 af.2).code = 0 ∧ af.1.op = 1
          then af.1.amount.toNat else 0)))
    simp only [] at ih'
    omega

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  refine ⟨?_, fun t a f hp h => pending_only hp h⟩
  have h := fold_balance tr (s, 0)
  simpa using h
