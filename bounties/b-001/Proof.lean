import TokenSwap

namespace TokenSwap

/-- Multiplying the two per-side bounds `a·s' ≤ a'·s` and `b·s' ≤ b'·s`. -/
private theorem cross {a b a' b' s s' : Nat} (ha : a * s' ≤ a' * s) (hb : b * s' ≤ b' * s) :
    a * b * s' ^ 2 ≤ a' * b' * s ^ 2 := by
  have h := Nat.mul_le_mul ha hb
  grind

/-- Deposit side: minting `liq` with `liq·eff ≤ use·s` keeps `eff / s` from dropping. -/
private theorem deposit_side {eff use s liq : Nat} (h : liq * eff ≤ use * s) :
    eff * (s + liq) ≤ (eff + use) * s := by
  rw [Nat.mul_add, Nat.add_mul]
  have c : eff * liq = liq * eff := Nat.mul_comm _ _
  omega

/-- Withdraw side: paying out `amount·eff / s` (rounded down) keeps `eff / s` from dropping. -/
private theorem withdraw_side {eff s amount : Nat} :
    eff * (s - amount) ≤ (eff - amount * eff / s) * s := by
  by_cases hle : amount ≤ s
  · have hout : amount * eff / s ≤ eff := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right eff hle
    have d := Nat.div_mul_le_self (amount * eff) s
    rw [Nat.sub_mul, Nat.mul_sub]
    have c : eff * amount = amount * eff := Nat.mul_comm _ _
    omega
  · have h0 : s - amount = 0 := by omega
    rw [h0]
    simp

private theorem deposit_core {effA effB useA useB s liq : Nat} (heA : 0 < effA) (heB : 0 < effB)
    (hA : liq ≤ useA * s / effA) (hB : liq ≤ useB * s / effB) :
    effA * effB * (s + liq) ^ 2 ≤ (effA + useA) * (effB + useB) * s ^ 2 :=
  cross (deposit_side ((Nat.le_div_iff_mul_le heA).1 hA))
        (deposit_side ((Nat.le_div_iff_mul_le heB).1 hB))

private theorem withdraw_core {effA effB s amount : Nat} :
    effA * effB * (s - amount) ^ 2 ≤
      (effA - amount * effA / s) * (effB - amount * effB / s) * s ^ 2 :=
  cross withdraw_side withdraw_side

end TokenSwap

open TokenSwap in
theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    have oA := hp.owedA_le
    have oB := hp.owedB_le
    have eA := hp.effectiveA_pos
    have eB := hp.effectiveB_pos
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals
      try subst pool'
      dsimp only
      rw [show ∀ u, pool.vaultA + u - pool.owedA = (pool.vaultA - pool.owedA) + u
            from fun u => by omega,
          show ∀ u, pool.vaultB + u - pool.owedB = (pool.vaultB - pool.owedB) + u
            from fun u => by omega,
          show ∀ l, pool.lpSupply + l + MINIMUM_LIQUIDITY
              = (pool.lpSupply + MINIMUM_LIQUIDITY) + l from fun l => by omega]
      exact deposit_core eA eB (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  | withdraw w w' amount minimumAOut minimumBOut h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold withdrawLiquidity at h
    ok_facts h
    try subst pool'
    dsimp only
    rw [show ∀ u, pool.vaultA - u - pool.owedA = (pool.vaultA - pool.owedA) - u
          from fun u => by omega,
        show ∀ u, pool.vaultB - u - pool.owedB = (pool.vaultB - pool.owedB) - u
          from fun u => by omega,
        show pool.lpSupply - amount + MINIMUM_LIQUIDITY
            = (pool.lpSupply + MINIMUM_LIQUIDITY) - amount from by omega]
    exact withdraw_core
  | swap w w' inputIsA input minimumOutput h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold swapTokens at h
    cases inputIsA <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
        not_true_eq_false, ↓reduceIte] at h <;> ok_facts h
    all_goals
      try subst pool'
      dsimp only
      apply Nat.mul_le_mul_right
      assumption
  | claim w w' h =>
    have oA := hp.owedA_le
    have oB := hp.owedB_le
    simp only [Pool.effectiveA, Pool.effectiveB] at *
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨rfl, -⟩ := h
      dsimp only
      simp
