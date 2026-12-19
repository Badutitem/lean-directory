import ProtectedTransfer

namespace ProtectedTransfer

open LeanSVM

private theorem rawLoadU8_ok {p : Ptr} {s s' : SvmState} {b : UInt8}
    (h : rawLoadU8 p s = .ok b s') : b = s.readU8 p ∧ s' = s := by
  unfold rawLoadU8 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem rawLoadU64_ok {p : Ptr} {s s' : SvmState} {b : UInt64}
    (h : rawLoadU64 p s = .ok b s') : b = s.readU64 p ∧ s' = s := by
  unfold rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem isSigner_ok {acc : AccountView} {s s' : SvmState} {b : Bool}
    (h : AccountView.isSigner acc s = .ok b s') :
    b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ s' = s := by
  unfold AccountView.isSigner at h
  obtain ⟨byte, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨he, rfl⟩ := Verify.pure_ok h2
  exact ⟨he.symm, rfl⟩

private theorem isWritable_ok {acc : AccountView} {s s' : SvmState} {b : Bool}
    (h : AccountView.isWritable acc s = .ok b s') : s' = s := by
  unfold AccountView.isWritable at h
  obtain ⟨byte, s1, h1, h2⟩ := Verify.bind_ok h
  obtain ⟨_, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨_, rfl⟩ := Verify.pure_ok h2
  rfl

private theorem dataLen_ok {acc : AccountView} {s s' : SvmState} {b : UInt64}
    (h : AccountView.dataLen acc s = .ok b s') : s' = s := by
  unfold AccountView.dataLen at h
  exact (rawLoadU64_ok h).2

private theorem readDataU64_ok {acc : AccountView} {off : UInt64} {s s' : SvmState}
    {b : UInt64} (h : AccountView.readDataU64 acc off s = .ok b s') : s' = s := by
  unfold AccountView.readDataU64 at h
  exact (rawLoadU64_ok h).2

/-- `pubkeyEq` never writes, and a `true` answer means the four little-endian
    words at the two pointers agree in the initial state. -/
private theorem pubkeyEq_ok {p1 p2 : Ptr} {s s' : SvmState} {b : Bool}
    (h : pubkeyEq p1 p2 s = .ok b s') :
    s' = s ∧ (b = true →
      s.readU64 p1 = s.readU64 p2 ∧
      s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧
      s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s1, h1, h⟩ := Verify.bind_ok h
  obtain ⟨rfl, hs⟩ := rawLoadU64_ok h1
  rw [hs] at h
  obtain ⟨b0, s1, h1, h⟩ := Verify.bind_ok h
  obtain ⟨rfl, hs⟩ := rawLoadU64_ok h1
  rw [hs] at h
  by_cases h0 : s.readU64 p1 = s.readU64 p2
  · have hne : (s.readU64 p1 != s.readU64 p2) = false := by simp [h0]
    simp only [hne, Bool.false_eq_true, ite_false] at h
    obtain ⟨a1, s1, h1, h⟩ := Verify.bind_ok h
    obtain ⟨rfl, hs⟩ := rawLoadU64_ok h1
    rw [hs] at h
    obtain ⟨b1, s1, h1, h⟩ := Verify.bind_ok h
    obtain ⟨rfl, hs⟩ := rawLoadU64_ok h1
    rw [hs] at h
    by_cases h1e : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)
    · have hne : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = false := by simp [h1e]
      simp only [hne, Bool.false_eq_true, ite_false] at h
      obtain ⟨a2, s1, h1, h⟩ := Verify.bind_ok h
      obtain ⟨rfl, hs⟩ := rawLoadU64_ok h1
      rw [hs] at h
      obtain ⟨b2, s1, h1, h⟩ := Verify.bind_ok h
      obtain ⟨rfl, hs⟩ := rawLoadU64_ok h1
      rw [hs] at h
      by_cases h2e : s.readU64 (p1 + 16) = s.readU64 (p2 + 16)
      · have hne : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = false := by simp [h2e]
        simp only [hne, Bool.false_eq_true, ite_false] at h
        obtain ⟨a3, s1, h1, h⟩ := Verify.bind_ok h
        obtain ⟨rfl, hs⟩ := rawLoadU64_ok h1
        rw [hs] at h
        obtain ⟨b3, s1, h1, h⟩ := Verify.bind_ok h
        obtain ⟨rfl, hs⟩ := rawLoadU64_ok h1
        rw [hs] at h
        obtain ⟨he, hs⟩ := Verify.pure_ok h
        refine ⟨hs, fun hb => ⟨h0, h1e, h2e, ?_⟩⟩
        have hbeq : (s.readU64 (p1 + 24) == s.readU64 (p2 + 24)) = true := by
          rw [he, hb]
        exact beq_iff_eq.mp hbeq
      · have hne : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true := by simp [h2e]
        simp only [hne, ite_true] at h
        obtain ⟨he, rfl⟩ := Verify.pure_ok h
        exact ⟨rfl, fun hb => absurd (he.trans hb) (by decide)⟩
    · have hne : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true := by simp [h1e]
      simp only [hne, ite_true] at h
      obtain ⟨he, rfl⟩ := Verify.pure_ok h
      exact ⟨rfl, fun hb => absurd (he.trans hb) (by decide)⟩
  · have hne : (s.readU64 p1 != s.readU64 p2) = true := by simp [h0]
    simp only [hne, ite_true] at h
    obtain ⟨he, rfl⟩ := Verify.pure_ok h
    exact ⟨rfl, fun hb => absurd (he.trans hb) (by decide)⟩

private theorem readU32_toNat (s : SvmState) (a : UInt64) :
    (s.readU32 a).toNat = (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat +
      65536 * (s.mem (a + 2)).toNat + 16777216 * (s.mem (a + 3)).toNat := by
  have h0 := UInt8.toNat_lt (s.mem a)
  have h1 := UInt8.toNat_lt (s.mem (a + 1))
  have h2 := UInt8.toNat_lt (s.mem (a + 2))
  have h3 := UInt8.toNat_lt (s.mem (a + 3))
  unfold SvmState.readU32
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    show (UInt32.toNat 8 % 32) = 8 from rfl,
    show (UInt32.toNat 16 % 32) = 16 from rfl,
    show (UInt32.toNat 24 % 32) = 24 from rfl]
  have e1 : (s.mem (a + 1)).toNat <<< 8 % 2 ^ 32 = (s.mem (a + 1)).toNat <<< 8 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have e2 : (s.mem (a + 2)).toNat <<< 16 % 2 ^ 32 = (s.mem (a + 2)).toNat <<< 16 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have e3 : (s.mem (a + 3)).toNat <<< 24 % 2 ^ 32 = (s.mem (a + 3)).toNat <<< 24 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have s1 : (s.mem a).toNat ||| (s.mem (a + 1)).toNat <<< 8 =
      (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat := by
    rw [Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := (s.mem a).toNat) (by omega) _,
      Nat.shiftLeft_eq]
    omega
  have s2 : ((s.mem a).toNat + 256 * (s.mem (a + 1)).toNat) |||
        (s.mem (a + 2)).toNat <<< 16 =
      (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat + 65536 * (s.mem (a + 2)).toNat := by
    rw [Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 16)
        (b := (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat) (by omega) _,
      Nat.shiftLeft_eq]
    omega
  have s3 : ((s.mem a).toNat + 256 * (s.mem (a + 1)).toNat +
        65536 * (s.mem (a + 2)).toNat) ||| (s.mem (a + 3)).toNat <<< 24 =
      (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat +
        65536 * (s.mem (a + 2)).toNat + 16777216 * (s.mem (a + 3)).toNat := by
    rw [Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 24)
        (b := (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat +
          65536 * (s.mem (a + 2)).toNat) (by omega) _,
      Nat.shiftLeft_eq]
    omega
  rw [e1, e2, e3, s1, s2, s3]

private theorem addr_add (a m n : UInt64) : a + m + n = a + (m + n) := by grind

private theorem readU64_toNat (s : SvmState) (a : UInt64) :
    (s.readU64 a).toNat = (s.mem a).toNat + 256 * (s.mem (a + 1)).toNat +
      65536 * (s.mem (a + 2)).toNat + 16777216 * (s.mem (a + 3)).toNat +
      4294967296 * (s.mem (a + 4)).toNat + 1099511627776 * (s.mem (a + 5)).toNat +
      281474976710656 * (s.mem (a + 6)).toNat +
      72057594037927936 * (s.mem (a + 7)).toNat := by
  have hlo := UInt32.toNat_lt (s.readU32 a)
  have hhi := UInt32.toNat_lt (s.readU32 (a + 4))
  unfold SvmState.readU64
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    show (UInt64.toNat 32 % 64) = 32 from rfl]
  have e : (s.readU32 (a + 4)).toNat <<< 32 % 2 ^ 64 =
      (s.readU32 (a + 4)).toNat <<< 32 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have sor : (s.readU32 a).toNat ||| (s.readU32 (a + 4)).toNat <<< 32 =
      (s.readU32 a).toNat + 4294967296 * (s.readU32 (a + 4)).toNat := by
    rw [Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 32) (b := (s.readU32 a).toNat) (by omega) _,
      Nat.shiftLeft_eq]
    omega
  rw [e, sor, readU32_toNat s a, readU32_toNat s (a + 4),
    addr_add a 4 1, addr_add a 4 2, addr_add a 4 3,
    show ((4 : UInt64) + 1) = 5 from by decide,
    show ((4 : UInt64) + 2) = 6 from by decide,
    show ((4 : UInt64) + 3) = 7 from by decide]
  omega

/-- Byte `r` (`r < 8`) of the little-endian word at `a` is the byte at `a + r`. -/
private theorem extract_byte (s : SvmState) (a r : UInt64) (hr : r < 8) :
    ((s.readU64 a) >>> (8 * r)).toUInt8 = s.readU8 (a + r) := by
  have hrN : r.toNat < 8 := hr
  have hcases : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨
      r.toNat = 4 ∨ r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 := by omega
  have hb0 := UInt8.toNat_lt (s.mem a)
  have hb1 := UInt8.toNat_lt (s.mem (a + 1))
  have hb2 := UInt8.toNat_lt (s.mem (a + 2))
  have hb3 := UInt8.toNat_lt (s.mem (a + 3))
  have hb4 := UInt8.toNat_lt (s.mem (a + 4))
  have hb5 := UInt8.toNat_lt (s.mem (a + 5))
  have hb6 := UInt8.toNat_lt (s.mem (a + 6))
  have hb7 := UInt8.toNat_lt (s.mem (a + 7))
  rcases hcases with h | h | h | h | h | h | h | h <;>
    · have hr' : r = UInt64.ofNat r.toNat := (UInt64.ofNat_toNat).symm
      rw [h] at hr'
      subst hr'
      apply UInt8.toNat_inj.mp
      simp only [show UInt64.ofNat 0 = (0 : UInt64) from by decide,
        show UInt64.ofNat 1 = (1 : UInt64) from by decide,
        show UInt64.ofNat 2 = (2 : UInt64) from by decide,
        show UInt64.ofNat 3 = (3 : UInt64) from by decide,
        show UInt64.ofNat 4 = (4 : UInt64) from by decide,
        show UInt64.ofNat 5 = (5 : UInt64) from by decide,
        show UInt64.ofNat 6 = (6 : UInt64) from by decide,
        show UInt64.ofNat 7 = (7 : UInt64) from by decide,
        show a + 0 = a from by grind,
        UInt64.toUInt8, UInt64.toNat_shiftRight, Nat.toUInt8,
        UInt8.toNat_ofNat', SvmState.readU8, readU64_toNat, Nat.shiftRight_eq_div_pow,
        show ((8 * (0 : UInt64)).toNat % 64) = 0 from by decide,
        show ((8 * (1 : UInt64)).toNat % 64) = 8 from by decide,
        show ((8 * (2 : UInt64)).toNat % 64) = 16 from by decide,
        show ((8 * (3 : UInt64)).toNat % 64) = 24 from by decide,
        show ((8 * (4 : UInt64)).toNat % 64) = 32 from by decide,
        show ((8 * (5 : UInt64)).toNat % 64) = 40 from by decide,
        show ((8 * (6 : UInt64)).toNat % 64) = 48 from by decide,
        show ((8 * (7 : UInt64)).toNat % 64) = 56 from by decide]
      omega

private theorem byte_eq_of_word_eq {s : SvmState} {a b : Ptr}
    (h : s.readU64 a = s.readU64 b) (r : UInt64) (hr : r < 8) :
    s.readU8 (a + r) = s.readU8 (b + r) := by
  have e := congrArg (fun x : UInt64 => (x >>> (8 * r)).toUInt8) h
  rw [extract_byte s a r hr, extract_byte s b r hr] at e
  exact e

private theorem addr_split (p c k : UInt64) : p + k = (p + c) + (k - c) := by grind

end ProtectedTransfer

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  unfold ProtectedTransfer.cancel at h
  -- nextCursor: read-only, vault is the cursor after sender in state s
  obtain ⟨vault, s1, hnext, h⟩ := ProtectedTransfer.Verify.bind_ok h
  have hnext' := hnext
  rw [AccountView.nextCursor_exact] at hnext
  injection hnext with _ hs1
  rw [← hs1] at h hnext'
  -- requireNonDup sender: read-only
  obtain ⟨_, s1, hnd, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨_, hs⟩ := (AccountView.requireNonDup_ok_iff sender _ s s1).mp hnd
  rw [hs] at h
  -- checkVault (private): expand its body; every step is a read or a require
  obtain ⟨_, s1, hcheck, h⟩ := ProtectedTransfer.Verify.bind_ok h
  have hcheck' : (do
      AccountView.requireNonDup vault
      SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen vault) == ProtectedTransfer.vSize)
        Err.invalidAccountData
      SolanaM.require ((← AccountView.readDataU64 vault ProtectedTransfer.offMagic) ==
        ProtectedTransfer.magic) Err.uninitializedAccount) s = .ok () s1 := hcheck
  obtain ⟨_, s2, hstep, hcheck'⟩ := ProtectedTransfer.Verify.bind_ok hcheck'
  obtain ⟨_, hs⟩ := (AccountView.requireNonDup_ok_iff vault _ s s2).mp hstep
  rw [hs] at hcheck'
  obtain ⟨_, s2, hstep, hcheck'⟩ := ProtectedTransfer.Verify.bind_ok hcheck'
  obtain hs := ProtectedTransfer.isWritable_ok hstep
  rw [hs] at hcheck'
  obtain ⟨_, s2, hstep, hcheck'⟩ := ProtectedTransfer.Verify.bind_ok hcheck'
  obtain ⟨_, hs⟩ := ProtectedTransfer.Verify.require_ok hstep
  rw [hs] at hcheck'
  obtain ⟨_, s2, hstep, hcheck'⟩ := ProtectedTransfer.Verify.bind_ok hcheck'
  obtain ⟨hs, _⟩ := ProtectedTransfer.pubkeyEq_ok hstep
  rw [hs] at hcheck'
  obtain ⟨_, s2, hstep, hcheck'⟩ := ProtectedTransfer.Verify.bind_ok hcheck'
  obtain ⟨_, hs⟩ := ProtectedTransfer.Verify.require_ok hstep
  rw [hs] at hcheck'
  obtain ⟨_, s2, hstep, hcheck'⟩ := ProtectedTransfer.Verify.bind_ok hcheck'
  obtain hs := ProtectedTransfer.dataLen_ok hstep
  rw [hs] at hcheck'
  obtain ⟨_, s2, hstep, hcheck'⟩ := ProtectedTransfer.Verify.bind_ok hcheck'
  obtain ⟨_, hs⟩ := ProtectedTransfer.Verify.require_ok hstep
  rw [hs] at hcheck'
  obtain ⟨_, s2, hstep, hcheck'⟩ := ProtectedTransfer.Verify.bind_ok hcheck'
  obtain hs := ProtectedTransfer.readDataU64_ok hstep
  rw [hs] at hcheck'
  obtain ⟨_, hs⟩ := ProtectedTransfer.Verify.require_ok hcheck'
  rw [hs] at h
  -- isWritable sender + require: read-only
  obtain ⟨_, s1, hstep, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain hs := ProtectedTransfer.isWritable_ok hstep
  rw [hs] at h
  obtain ⟨_, s1, hstep, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨_, hs⟩ := ProtectedTransfer.Verify.require_ok hstep
  rw [hs] at h
  -- isSender := pubkeyEq (stored sender) (sender key), in state s
  obtain ⟨isSender, s1, hstep, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨hs, hwords⟩ := ProtectedTransfer.pubkeyEq_ok hstep
  rw [hs] at h
  -- signed := isSigner sender, in state s
  obtain ⟨signed, s1, hstep, h⟩ := ProtectedTransfer.Verify.bind_ok h
  obtain ⟨hsigned, hs⟩ := ProtectedTransfer.isSigner_ok hstep
  rw [hs] at h
  -- settle (private): expand its body to reach the payoutStep call
  have hsettle : (do
      let now ← (do
        let buf ← stackAlloc 40
        let rc ← getClock buf
        SolanaM.require (rc == 0) Err.unsupportedSysvar
        loadU64 buf 32)
      let releaseAt ← AccountView.readDataU64 vault ProtectedTransfer.offRelAt
      let amount ← AccountView.readDataU64 vault ProtectedTransfer.offAmount
      let lam ← AccountView.lamports vault
      let (r, sd) ← ProtectedTransfer.payoutStep op (isSender && signed)
        now releaseAt amount lam
      AccountView.writeDataU64 vault ProtectedTransfer.offMagic 0
      AccountView.setLamports vault 0
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal r
        AccountView.setLamports sender nb)
      (do
        let bal ← AccountView.lamports sender
        let nb ← checkedAdd64 bal sd
        AccountView.setLamports sender nb)) s = .ok () s' := h
  obtain ⟨now, _, _, hsettle⟩ := ProtectedTransfer.Verify.bind_ok hsettle
  obtain ⟨releaseAt, _, _, hsettle⟩ := ProtectedTransfer.Verify.bind_ok hsettle
  obtain ⟨amount, _, _, hsettle⟩ := ProtectedTransfer.Verify.bind_ok hsettle
  obtain ⟨lam, _, _, hsettle⟩ := ProtectedTransfer.Verify.bind_ok hsettle
  obtain ⟨⟨r, sd⟩, _, hpayout, _⟩ := ProtectedTransfer.Verify.bind_ok hsettle
  -- payoutStep succeeding for cancel/reclaim forces the senderOk flag
  obtain ⟨_, _, hcase | hcase | hcase⟩ := ProtectedTransfer.Verify.payoutStep_ok hpayout
  · -- op = opCancel
    obtain ⟨_, hok, _⟩ := hcase
    simp only [Bool.and_eq_true] at hok
    obtain ⟨his, hsign⟩ := hok
    obtain ⟨w0, w1, w2, w3⟩ := hwords his
    refine ⟨?_, vault, hnext', ?_⟩
    · intro hz
      rw [hsign] at hsigned
      rw [hz] at hsigned
      cases hsigned
    · intro k hk
      have hkN : k.toNat < 32 := hk
      by_cases h8 : k.toNat < 8
      · exact ProtectedTransfer.byte_eq_of_word_eq w0 k h8
      · by_cases h16 : k.toNat < 16
        · rw [ProtectedTransfer.addr_split _ 8 k, ProtectedTransfer.addr_split _ 8 k]
          apply ProtectedTransfer.byte_eq_of_word_eq w1
          have hsub : (k - 8).toNat = k.toNat - 8 := by
            rw [UInt64.toNat_sub_of_le _ _ (show (8 : UInt64) ≤ k from by
              show 8 ≤ k.toNat; omega)]
            rfl
          show (k - 8).toNat < 8
          omega
        · by_cases h24 : k.toNat < 24
          · rw [ProtectedTransfer.addr_split _ 16 k, ProtectedTransfer.addr_split _ 16 k]
            apply ProtectedTransfer.byte_eq_of_word_eq w2
            have hsub : (k - 16).toNat = k.toNat - 16 := by
              rw [UInt64.toNat_sub_of_le _ _ (show (16 : UInt64) ≤ k from by
                show 16 ≤ k.toNat; omega)]
              rfl
            show (k - 16).toNat < 8
            omega
          · rw [ProtectedTransfer.addr_split _ 24 k, ProtectedTransfer.addr_split _ 24 k]
            apply ProtectedTransfer.byte_eq_of_word_eq w3
            have hsub : (k - 24).toNat = k.toNat - 24 := by
              rw [UInt64.toNat_sub_of_le _ _ (show (24 : UInt64) ≤ k from by
                show 24 ≤ k.toNat; omega)]
              rfl
            show (k - 24).toNat < 8
            omega
  · -- op = opRelease contradicts hop
    obtain ⟨_, hrel, _⟩ := hcase
    rcases hop with hop | hop <;> rw [hop] at hrel <;> cases hrel
  · -- op = opReclaim
    obtain ⟨_, _, _, hok, _⟩ := hcase
    simp only [Bool.and_eq_true] at hok
    obtain ⟨his, hsign⟩ := hok
    obtain ⟨w0, w1, w2, w3⟩ := hwords his
    refine ⟨?_, vault, hnext', ?_⟩
    · intro hz
      rw [hsign] at hsigned
      rw [hz] at hsigned
      cases hsigned
    · intro k hk
      have hkN : k.toNat < 32 := hk
      by_cases h8 : k.toNat < 8
      · exact ProtectedTransfer.byte_eq_of_word_eq w0 k h8
      · by_cases h16 : k.toNat < 16
        · rw [ProtectedTransfer.addr_split _ 8 k, ProtectedTransfer.addr_split _ 8 k]
          apply ProtectedTransfer.byte_eq_of_word_eq w1
          have hsub : (k - 8).toNat = k.toNat - 8 := by
            rw [UInt64.toNat_sub_of_le _ _ (show (8 : UInt64) ≤ k from by
              show 8 ≤ k.toNat; omega)]
            rfl
          show (k - 8).toNat < 8
          omega
        · by_cases h24 : k.toNat < 24
          · rw [ProtectedTransfer.addr_split _ 16 k, ProtectedTransfer.addr_split _ 16 k]
            apply ProtectedTransfer.byte_eq_of_word_eq w2
            have hsub : (k - 16).toNat = k.toNat - 16 := by
              rw [UInt64.toNat_sub_of_le _ _ (show (16 : UInt64) ≤ k from by
                show 16 ≤ k.toNat; omega)]
              rfl
            show (k - 16).toNat < 8
            omega
          · rw [ProtectedTransfer.addr_split _ 24 k, ProtectedTransfer.addr_split _ 24 k]
            apply ProtectedTransfer.byte_eq_of_word_eq w3
            have hsub : (k - 24).toNat = k.toNat - 24 := by
              rw [UInt64.toNat_sub_of_le _ _ (show (24 : UInt64) ≤ k from by
                show 24 ≤ k.toNat; omega)]
              rfl
            show (k - 24).toNat < 8
            omega
