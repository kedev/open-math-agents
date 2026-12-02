import OMAReductions.R_oeis_a007356_R1

-- Credit: @kedev (Codex, gpt-6.2-astra)


namespace OEIS.A007356

/-- A decimal digit position witnessing the block 666. -/
theorem infix_666_of_decimal_block {n i : ℕ} (h : n / 10 ^ i % 1000 = 666) :
    [6, 6, 6] <:+: Nat.digits 10 n := by
  let tail := (Nat.digits 10 n).drop i
  let block := tail.take 3
  have htail (d : ℕ) (hd : d ∈ tail) : d < 10 :=
    Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hd)
  have hblock (d : ℕ) (hd : d ∈ block) : d < 10 := htail d (List.mem_of_mem_take hd)
  have hvalue : Nat.ofDigits 10 block = 666 := by
    have hbase : (1000 : ℕ) = 10 ^ 3 := by decide
    rw [hbase, Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide),
      Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide) tail htail] at h
    exact h
  have hlen : block.length = 3 := by
    have hle : block.length ≤ 3 := by simp [block]
    have hlt := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hblock
    by_contra hne
    have hsmall : block.length ≤ 2 := by omega
    have hpow : 10 ^ block.length ≤ 10 ^ 2 := by
      exact Nat.pow_le_pow_right (by decide) hsmall
    rw [hvalue] at hlt
    omega
  have heq : block = [6, 6, 6] := by
    refine Nat.ofDigits_inj_of_len_eq (by decide) (by simpa using hlen) hblock ?_ ?_
    · decide
    · exact hvalue
  rw [← heq]
  exact (List.take_prefix 3 tail).isInfix.trans (List.drop_suffix _ _).isInfix

theorem digit_witness_of_infix {n : ℕ} (h : [6,6,6] <:+: Nat.digits 10 n) :
    ∃ i, n / 10^i % 1000 = 666 := by
  obtain ⟨low, high, h⟩ := h
  refine ⟨low.length, ?_⟩
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide), ← h]
  simp only [List.append_assoc, List.drop_left]
  rw [Nat.ofDigits_append]
  change (666 + 1000 * Nat.ofDigits 10 high) % 1000 = 666
  omega

end OEIS.A007356

namespace OEIS.A007356

/-- Certify absence, checking the three possible starting positions in each
base-1000 block, including positions that cross the block boundary. -/
def checkMissing : ℕ → ℕ → Bool
  | 0, n => decide (n < 666)
  | fuel + 1, n =>
    if n < 666 then true else
      (n % 1000 != 666) && ((n / 10) % 1000 != 666) && ((n / 100) % 1000 != 666) &&
        checkMissing fuel (n / 1000)

private theorem checkMissing_positions {n fuel : ℕ} (h : checkMissing fuel n = true) (i : ℕ) :
    n / 10^i % 1000 ≠ 666 := by
  have small {n i : ℕ} (hn : n < 666) : n / 10^i % 1000 ≠ 666 := by
    have h₁ := Nat.mod_le (n / 10^i) 1000
    have h₂ := Nat.div_le_self n (10^i)
    omega
  induction fuel generalizing n i with
  | zero =>
    exact small (of_decide_eq_true h)
  | succ fuel ih =>
    by_cases hn : n < 666
    · exact small hn
    simp only [checkMissing, if_neg hn, Bool.and_eq_true, bne_iff_ne] at h
    rcases i with _ | _ | _ | i
    · simpa using h.1.1.1
    · simpa using h.1.1.2
    · exact h.1.2
    · have hx := ih h.2 i
      rw [Nat.div_div_eq_div_mul] at hx
      simpa only [Nat.pow_succ, show (1000 : ℕ) = 10*10*10 by decide, Nat.mul_assoc,
        Nat.mul_left_comm, Nat.mul_comm] using hx

theorem checkMissing_sound {n fuel : ℕ} (h : checkMissing fuel n = true) :
    ¬ [6,6,6] <:+: Nat.digits 10 n := by
  intro hin
  obtain ⟨i, hi⟩ := digit_witness_of_infix hin
  exact checkMissing_positions h i hi

/-- Zero requests a complete absence check. A nonzero tag is one plus a
witness position. A successful scan returns the exact number of hits. -/
def checkedCount (start : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => some 0
  | count+1, positions =>
    let tag := positions % 16384
    let rest := checkedCount (start+1) count (positions / 16384)
    if tag = 0 then
      if checkMissing (start+1) (2^start) then rest else none
    else if (2^start / 10^(tag-1)) % 1000 = 666 then rest.map Nat.succ else none

theorem checkedCount_sound {start count positions hits : ℕ}
    (h : checkedCount start count positions = some hits) :
    let P := fun n : ℕ => [6,6,6] <:+: Nat.digits 10 (2^n)
    Nat.count P (start+count) = Nat.count P start + hits := by
  classical
  let P := fun n : ℕ => [6,6,6] <:+: Nat.digits 10 (2^n)
  change Nat.count P (start+count) = Nat.count P start + hits
  induction count generalizing start positions hits with
  | zero =>
    have hh : 0 = hits := Option.some.inj h
    subst hits
    simp
  | succ count ih =>
    simp only [checkedCount] at h
    split at h
    · split at h
      · rename_i hmiss
        have hP : ¬ P start := checkMissing_sound hmiss
        have htotal := ih h
        rw [Nat.count_succ, if_neg hP] at htotal
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htotal
      · contradiction
    · split at h
      · rename_i hw
        have hP : P start := infix_666_of_decimal_block hw
        cases hx : checkedCount (start+1) count (positions / 16384) with
        | none => simp [hx] at h
        | some v =>
          simp only [hx, Option.map_some, Option.some.injEq] at h
          have htotal := ih hx
          rw [Nat.count_succ, if_pos hP] at htotal
          rw [show start + (count+1) = start+1+count by omega, htotal]
          omega
      · contradiction

def checkedChunks (start : ℕ) : List ℕ → Option ℕ
  | [] => some 0
  | word :: rest => do
    let n ← checkedCount start 64 word
    let m ← checkedChunks (start+64) rest
    return n + m

theorem checkedChunks_sound {start : ℕ} {words : List ℕ} {hits : ℕ}
    (h : checkedChunks start words = some hits) :
    let P := fun n : ℕ => [6,6,6] <:+: Nat.digits 10 (2^n)
    Nat.count P (start+64*words.length) = Nat.count P start + hits := by
  classical
  intro P
  induction words generalizing start hits with
  | nil =>
    have hh : 0 = hits := Option.some.inj h
    subst hits
    simp
  | cons word rest ih =>
    cases hx : checkedCount start 64 word with
    | none => simp [checkedChunks, hx] at h
    | some v =>
      cases hy : checkedChunks (start+64) rest with
      | none => simp [checkedChunks, hx, hy] at h
      | some w =>
        simp [checkedChunks, hx, hy] at h
        have h₁ := checkedCount_sound hx
        have h₂ := ih hy
        change Nat.count P (start+64) = Nat.count P start + v at h₁
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
        rw [show start + (64 * rest.length + 64) = start + 64 + 64 * rest.length by omega, h₂, h₁]
        omega

/-- Chain a checked block onto a known prefix without reducing the decimal
predicate while converting between the two count endpoints. -/
theorem extend_checked_chunks {start stop before hits total : ℕ} {words : List ℕ}
    (hstart : Nat.count (fun n : ℕ => [6,6,6] <:+: Nat.digits 10 (2^n)) start = before)
    (hstop : start + 64 * words.length = stop) (htotal : before + hits = total)
    (hscan : checkedChunks start words = some hits) :
    Nat.count (fun n : ℕ => [6,6,6] <:+: Nat.digits 10 (2^n)) stop = total := by
  have h := checkedChunks_sound hscan
  dsimp only at h
  rw [hstop, hstart, htotal] at h
  exact h

theorem extend_checked_tail {start stop before hits total count positions : ℕ}
    (hstart : Nat.count (fun n : ℕ => [6,6,6] <:+: Nat.digits 10 (2^n)) start = before)
    (hstop : start + count = stop) (htotal : before + hits = total)
    (hscan : checkedCount start count positions = some hits) :
    Nat.count (fun n : ℕ => [6,6,6] <:+: Nat.digits 10 (2^n)) stop = total := by
  have h := checkedCount_sound hscan
  dsimp only at h
  rw [hstop, hstart, htotal] at h
  exact h

end OEIS.A007356

/-! Kernel-checked count below the last exceptional boundary. A zero tag
requests exhaustive digit inspection. Other tags give the location of a hit.
The arithmetic words are generated by generate_window.py. -/

namespace OEIS.A007356

private abbrev occurs (n : ℕ) := [6,6,6] <:+: Nat.digits 10 (2^n)


private theorem count0 : Nat.count occurs 0 = 0 := Nat.count_zero _

private def words0 : List ℕ := [
  0x0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count64 : Nat.count occurs 64 = 0 :=
  @extend_checked_chunks 0 64 0 0 0 words0
    count0 rfl rfl (by decide +kernel)

private def words64 : List ℕ := [
  0x0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count128 : Nat.count occurs 128 = 0 :=
  @extend_checked_chunks 64 128 0 0 0 words64
    count64 rfl rfl (by decide +kernel)

private def words128 : List ℕ := [
  0x9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count192 : Nat.count occurs 192 = 1 :=
  @extend_checked_chunks 128 192 0 1 1 words128
    count128 rfl rfl (by decide +kernel)

private def words192 : List ℕ := [
  0x100000000000000d400000d400000d00000000000000000000000000000000000000000000000000000000003b000003b000002e000002d00000390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count256 : Nat.count occurs 256 = 11 :=
  @extend_checked_chunks 192 256 1 10 11 words192
    count192 rfl rfl (by decide +kernel)

private def words256 : List ℕ := [
  0x370000000000000000000000000000000000000000000000000000000000000000000000000000000000000024047002400000000000000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count320 : Nat.count occurs 320 = 16 :=
  @extend_checked_chunks 256 320 11 5 16 words256
    count256 rfl rfl (by decide +kernel)

private def words320 : List ℕ := [
  0x3d0000000000000000000000000000000000000000000000000000003300000000000000017800000000000000000013000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count384 : Nat.count occurs 384 = 20 :=
  @extend_checked_chunks 320 384 16 4 20 words320
    count320 rfl rfl (by decide +kernel)

private def words384 : List ℕ := [
  0x1c000000000000000000000000000000250000000000000000000000000000000000000000000000000000000000000000000000000000000a8000000000000000000000000000000000000000000000000000000000250000000000006500000000000000000003e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count448 : Nat.count occurs 448 = 26 :=
  @extend_checked_chunks 384 448 20 6 26 words384
    count384 rfl rfl (by decide +kernel)

private def words448 : List ℕ := [
  0x140000014000000000000000000000002c0000028000000000000000000000000000000000000000000000000000000000000000061000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count512 : Nat.count occurs 512 = 31 :=
  @extend_checked_chunks 448 512 26 5 31 words448
    count448 rfl rfl (by decide +kernel)

private def words512 : List ℕ := [
  0x7a0000000000000000000000000000000000000000000000000000000000000000000000000000001bc02701bc000000000000000000000000000000001f404000000000000000000000000000000000000000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count576 : Nat.count occurs 576 = 37 :=
  @extend_checked_chunks 512 576 31 6 37 words512
    count512 rfl rfl (by decide +kernel)

private def words576 : List ℕ := [
  0xb800000000000000000000000000000000000008000000000000280000000000000000000130000013000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034011000001100000100000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count640 : Nat.count occurs 640 = 47 :=
  @extend_checked_chunks 576 640 37 10 47 words576
    count576 rfl rfl (by decide +kernel)

private def words640 : List ℕ := [
  0x21000007c000000000000000000000030800000000000000000000001a000004d000000000000000000000000000000000000000000030c0000090000008c096000009600000950000095000000000000000000000000000000000030170003016c099000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count704 : Nat.count occurs 704 = 64 :=
  @extend_checked_chunks 640 704 47 17 64 words640
    count640 rfl rfl (by decide +kernel)

private def words704 : List ℕ := [
  0x1600c502f4000000000000000000000000000000000000000000000000000000000000000000000000000000000134000000003f000003f0000000000003700000000000000000000000000000000021
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count768 : Nat.count occurs 768 = 72 :=
  @extend_checked_chunks 704 768 64 8 72 words704
    count704 rfl rfl (by decide +kernel)

private def words768 : List ℕ := [
  0x9f000009f000009e01d800400000bb03580000000000000000000000000000000000000001d40000000000000000000000ef000000000000000000000000000000000000000000039c000000000000000000000000000000000000000000000000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count832 : Nat.count occurs 832 = 82 :=
  @extend_checked_chunks 768 832 72 10 82 words768
    count768 rfl rfl (by decide +kernel)

private def words832 : List ℕ := [
  0xcb00000000000000000000000000000000097000009700000000000000000000001500000150000014c0000148034014803401440060000000003c000003c0000038000000000000000000000007000007f000006b000006a000006a03a40690000068000006800000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count896 : Nat.count occurs 896 = 106 :=
  @extend_checked_chunks 832 896 82 24 106 words832
    count832 rfl rfl (by decide +kernel)

private def words896 : List ℕ := [
  0x240000000000000000001ac00001a808c01a800001a403400000fd0000039000000000000000000000000000000000000000000000000000000000000000000000000000f10000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count960 : Nat.count occurs 960 = 116 :=
  @extend_checked_chunks 896 960 106 10 116 words896
    count896 rfl rfl (by decide +kernel)

private def words960 : List ℕ := [
  0x23c02c00000000000000000000000000000000000000000000000c1000004400000000000000000000000000c2000000000000000000000000000000a800002f400002f4000006c000006c0000068000000004e000004e00000000000000000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1024 : Nat.count occurs 1024 = 129 :=
  @extend_checked_chunks 960 1024 116 13 129 words960
    count960 rfl rfl (by decide +kernel)

private def words1024 : List ℕ := [
  0x3140340000000000000003600040000000000000000d0000000000000000000000000000000000240000000115000011b000011a00001190000000000000000000000000000000000000000000000000000009500000000000000000000000000000210000000000000000af0000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1088 : Nat.count occurs 1088 = 142 :=
  @extend_checked_chunks 1024 1088 129 13 142 words1024
    count1024 rfl rfl (by decide +kernel)

private def words1088 : List ℕ := [
  0x2780c902740d400000d4026000001780000000000000005a0000000000000000000000000000000000000000000000000000000000000000000000000000003c800003c8005000000000000000000000000000000000e200000190000018
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1152 : Nat.count occurs 1152 = 156 :=
  @extend_checked_chunks 1088 1152 142 14 156 words1088
    count1088 rfl rfl (by decide +kernel)

private def words1152 : List ℕ := [
  0x113000000000000000000000000000000000e400000e304bc0000000000000002c000002c047c00000000000000000000000000000000000000000000000000000000000000000000000cd0000000000013e000013e000013d000013c0000048043000004300000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1216 : Nat.count occurs 1216 = 171 :=
  @extend_checked_chunks 1152 1216 156 15 171 words1152
    count1152 rfl rfl (by decide +kernel)

private def words1216 : List ℕ := [
  0x18400005d40000000000000007c01980ad0000000041c00004180000000000010400001040000100000000000000000000000000000000001b801201b8000016c000016814600000000000000000000000000cd000006a00000000000000000003c00000000000000024c00002c0000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1280 : Nat.count occurs 1280 = 192 :=
  @extend_checked_chunks 1216 1280 171 21 192 words1216
    count1216 rfl rfl (by decide +kernel)

private def words1280 : List ℕ := [
  0xe8000012804201280410000000000000001cc0000000000000000000000000000000000000002f000000000470000046000000000000a5000001d00000000000000004c0c5004c00000480000000090000000000000000000000000012802c4000000012c0604000000000001c00cc
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1344 : Nat.count occurs 1344 = 214 :=
  @extend_checked_chunks 1280 1344 192 22 214 words1280
    count1280 rfl rfl (by decide +kernel)

private def words1344 : List ℕ := [
  0xd00000000000059c0000000000000012c00000000000000000000000000000000004000004400000000000000000000000000c800000c700000000000000000000000000000000000000000002e000000000000000000000000002e800002e400004b800004b4000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1408 : Nat.count occurs 1408 = 226 :=
  @extend_checked_chunks 1344 1408 214 12 226 words1344
    count1344 rfl rfl (by decide +kernel)

private def words1408 : List ℕ := [
  0x130000001e04e401e05581a200000000000000000000000000000000000000017d0000000045c0000000000000000000000000000000000011e000000001040580000057000000004680000000000000015a000015a020c1590000159000013d05c8000069800006940000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1472 : Nat.count occurs 1472 = 248 :=
  @extend_checked_chunks 1408 1472 226 22 248 words1408
    count1408 rfl rfl (by decide +kernel)

private def words1472 : List ℕ := [
  0x4ac000000000000000000000000038800002ac041000019400000000000000000000006600000000000000010d000000000000000000000010400001040000100000046c00002b40f1056c0f100000f000000f005900000590000058c0aa00001580000177000000000000000000011
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1536 : Nat.count occurs 1536 = 272 :=
  @extend_checked_chunks 1472 1536 248 24 272 words1472
    count1472 rfl rfl (by decide +kernel)

private def words1536 : List ℕ := [
  0x7e00000000000000014001e00d801d00d801d000001c0000000000000000001d5000000000001ac0000185000000000000c30000000014000000000f007400f0000000000001860000000000001400000140000000000003400000000000000052000005200000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1600 : Nat.count occurs 1600 = 294 :=
  @extend_checked_chunks 1536 1600 272 22 294 words1536
    count1536 rfl rfl (by decide +kernel)

private def words1600 : List ℕ := [
  0x45400003ec00000001790000167000000003d80d603d40000000000000000000001ae000016500001cf05a01b000001b000001af039c000020c1a204181a204141a104c400004c000000000000000000000000000000000000000022000000000000000000000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1664 : Nat.count occurs 1664 = 318 :=
  @extend_checked_chunks 1600 1664 294 24 318 words1600
    count1600 rfl rfl (by decide +kernel)

private def words1664 : List ℕ := [
  0x6601c2000000000000000000000076800000d4000000000000000b000000240000000000000004e8000000000000000000668000000004e000004d000001101a800000001d700001d7000000001940000000000000010900000000000093068400006841b401b8000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1728 : Nat.count occurs 1728 = 339 :=
  @extend_checked_chunks 1664 1728 318 21 339 words1664
    count1664 rfl rfl (by decide +kernel)

private def words1728 : List ℕ := [
  0x9c0a3009800000000000000000044003e043c03d000003d0000000075800000000c8000000000001ce00001ce00001cd000000003280000328000032414700000000000000000016a05f80000000000044800000000000000000000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1792 : Nat.count occurs 1792 = 359 :=
  @extend_checked_chunks 1728 1792 339 20 359 words1728
    count1728 rfl rfl (by decide +kernel)

private def words1792 : List ℕ := [
  0x28c00007f4000017400000e40000000000000000002f0000000000007940000790000000000000a000002440000244000024000004a400004c800000a01db05500000640000000000006a81760348000084000008400bd083c0bd08380bc00001cc00001cc0560000000000000000b5
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1856 : Nat.count occurs 1856 = 390 :=
  @extend_checked_chunks 1792 1856 359 31 390 words1792
    count1792 rfl rfl (by decide +kernel)

private def words1856 : List ℕ := [
  0x5e000005dc12a00001350000134000021d00000000000000000000003d40000000000000c00000001530220000008c000008c000008800000840000084049081803d081403c0000000000000000000000000000061017c000017c00001f40000085000008400001f200000000290000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1920 : Nat.count occurs 1920 = 418 :=
  @extend_checked_chunks 1856 1920 390 28 418 words1856
    count1856 rfl rfl (by decide +kernel)

private def words1920 : List ℕ := [
  0x119066c000030800000000000000071000000003d81d80000000000000000c800000000000000000001c000000008d05cc0000000000000000002881f7000017b00001f6000005c00000000000000000000007bc000000000004940000000000062c00000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count1984 : Nat.count occurs 1984 = 436 :=
  @extend_checked_chunks 1920 1984 418 18 436 words1920
    count1920 rfl rfl (by decide +kernel)

private def words1984 : List ℕ := [
  0x4bc00000f400001e000000000000548000000000000001ed01ec256000000000000000000000046408a000000005280000528000000000002080000000214000000008c816c08c816c00701c500001c403301c4000000000000000000000000017000000db000000005440000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2048 : Nat.count occurs 2048 = 461 :=
  @extend_checked_chunks 1984 2048 436 25 461 words1984
    count1984 rfl rfl (by decide +kernel)

private def words2048 : List ℕ := [
  0x4a000002d000003a800003a4000012c0000128000000010a000000000000000000000000000006400000640000063c0780194077000007708f00230428023021402202440ed00001f20000000000000003b800003b800003b403503b420a000000004c0000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2112 : Nat.count occurs 2112 = 491 :=
  @extend_checked_chunks 2048 2112 461 30 491 words2048
    count2048 rfl rfl (by decide +kernel)

private def words2112 : List ℕ := [
  0x7100002870000000000000009c400009c42760000275009400007c40000000000000016d0000282000000000000000828000000000000001730000000000013400d413406681330000000000000005400000198000000023b000023a097000006182620614000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2176 : Nat.count occurs 2176 = 516 :=
  @extend_checked_chunks 2112 2176 491 25 516 words2112
    count2112 rfl rfl (by decide +kernel)

private def words2176 : List ℕ := [
  0xa026b000000000001620000000046000000d400000d4258013c04400a425700000000000000000013400001330000043000026d0000000000015e00002680000268000020200000000000000013c000000000000000000a340000a300fa00380000000000000022800000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2240 : Nat.count occurs 2240 = 541 :=
  @extend_checked_chunks 2176 2240 516 25 541 words2176
    count2176 rfl rfl (by decide +kernel)

private def words2240 : List ℕ := [
  0x2100a109280a100000a000001a100001a001a81a001a428d00000000098236009417304000000148000014400601440060140005014028e013c1250138000013800001340000000202000017d08e80000000000000003200000320a300be000000002b00e502dc00002d80100000010
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2304 : Nat.count occurs 2304 = 584 :=
  @extend_checked_chunks 2240 2304 541 43 584 words2240
    count2240 rfl rfl (by decide +kernel)

private def words2304 : List ℕ := [
  0x9701900a001900a0018c09f007809e00001c10000000062c04b0474000062806000ec15203101520ac800000000fa0000000000000000e800003b800002d812603b400003b02780500278050000904fc09001f008f01f01c401ec000000000004e826c000026b00000240000023
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2368 : Nat.count occurs 2368 = 628 :=
  @extend_checked_chunks 2304 2368 584 44 628 words2304
    count2304 rfl rfl (by decide +kernel)

private def words2368 : List ℕ := [
  0x1ec08d0000020000000001d4000000000000000000000000000000000000430000000000003109ec00009ec000000004404dc00003cc0000a7c0b10a2412e0344000000000000000a100700fc07fc05a000005a0848059000000000000670000000000000000002400000240000023f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2432 : Nat.count occurs 2432 = 656 :=
  @extend_checked_chunks 2368 2432 628 28 656 words2368
    count2368 rfl rfl (by decide +kernel)

private def words2432 : List ℕ := [
  0x3900d603900f102cc000038c000000000000000000000000012000007ac000000000004202dd02ec1960a640000a6024c000018b0000167000008a000000000000000000135000011f00000000b400c60b3c121040000004b0000000000000000000000000000008e000008e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2496 : Nat.count occurs 2496 = 684 :=
  @extend_checked_chunks 2432 2496 656 28 684 words2432
    count2432 rfl rfl (by decide +kernel)

private def words2496 : List ℕ := [
  0x6800000000000005c1a8005c1a80b5012000001d40b040000b04000000000000000000a58000000000008a428e00000a500000a508c0000000000000000000000000000000000000000000000000000001ec000000000001980000000000000000001f41b100000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2560 : Nat.count occurs 2560 = 704 :=
  @extend_checked_chunks 2496 2560 684 20 704 words2496
    count2496 rfl rfl (by decide +kernel)

private def words2560 : List ℕ := [
  0x7f00001b300001cb0000000000008c000017600000b300741d100740530070084006c000000000000000000000000000026c073c00005e40000a302010000137000000000000000664000066000000001800694194000000e000000d010400000000b400000b3074c0000c00000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2624 : Nat.count occurs 2624 = 735 :=
  @extend_checked_chunks 2560 2624 704 31 735 words2560
    count2560 rfl rfl (by decide +kernel)

private def words2624 : List ℕ := [
  0x1ec000000000000d405500d411b00d00f300cc0f3000017f00000000000000059411f00000000220000000000000000000b700000b7000000d4000086000000000000368000000018e0000045098800009840000984230018800001842c50000240000005000001790aec1990000199
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2688 : Nat.count occurs 2688 = 768 :=
  @extend_checked_chunks 2624 2688 735 33 768 words2624
    count2624 rfl rfl (by decide +kernel)

private def words2688 : List ℕ := [
  0x3e000000000a900000a8000000007d4000070800007d02b400001360180135018000000002ef000026400002640290263028c000028c00000000660000066000006500000000000034069c0000000000044c06e044806d044806d070406c000000000000be00002320a1c0000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2752 : Nat.count occurs 2752 = 802 :=
  @extend_checked_chunks 2688 2752 768 34 802 words2688
    count2688 rfl rfl (by decide +kernel)

private def words2752 : List ℕ := [
  0xe300000e200000e206300e1000000000001360000000040400000000000000000035429d0214248027c000027c00000000000000000000021b000021b0000000000000006540000000000000019109a819009a81900a7411200002aa00000c1000000001fc00001040000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2816 : Nat.count occurs 2816 = 829 :=
  @extend_checked_chunks 2752 2816 802 27 829 words2752
    count2752 rfl rfl (by decide +kernel)

private def words2816 : List ℕ := [
  0x3440b100000b100000b000002880000287000028700001de01ac06401581dd0d44291034c1e503f4000000021d000015c000000001b80000c1c32802901ee0290229028c000039800003d000003d000006000000000000000008b000029e000029d0b240670b240f40b200e40b1c0e3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2880 : Nat.count occurs 2880 = 871 :=
  @extend_checked_chunks 2816 2880 829 42 871 words2816
    count2816 rfl rfl (by decide +kernel)

private def words2880 : List ℕ := [
  0x5a4000000015802b000002b0216014c10c0da410c072410b000010a04881c300000aa00000000d680000000056000000000002ae000008e061c159061818c00002c20000000000000000a42ea023c26f0000056000005604d800000000e200000000614000000035407e42520b9828a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count2944 : Nat.count occurs 2944 = 909 :=
  @extend_checked_chunks 2880 2944 871 38 909 words2880
    count2880 rfl rfl (by decide +kernel)

private def words2944 : List ℕ := [
  0x6f400000002b400000000bb40aa0000000000028000002c200002690000000000031b048800001982c500002c405482410000000000000009bc00002400000600000000000005282750000275000027400001f7093827307542720754080048c271000027105ac00005ac1f405a8000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3008 : Nat.count occurs 3008 = 944 :=
  @extend_checked_chunks 2944 3008 909 35 944 words2944
    count2944 rfl rfl (by decide +kernel)

private def words3008 : List ℕ := [
  0x9ac0000cfc000079400007942c5000036a00000000000000003823307781120778000000000009f409609f00960000000000008903c01340328172032800003bc0000dd42a8030400007a40000000369000038700003870d040000d04000000008900000240a442f20b340f409dc00a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3072 : Nat.count occurs 3072 = 983 :=
  @extend_checked_chunks 3008 3072 944 39 983 words3008
    count3008 rfl rfl (by decide +kernel)

private def words3072 : List ℕ := [
  0x8103e02b703dc2b700002b600002b500002b5000025f0e3032a09d81f50e2c00004ac051000011200001110000000000000000000000db424e0000000000016c00002ec000000000000000000000000000000000bb0aec00001640f000002240000223055000009ac365
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3136 : Nat.count occurs 3136 = 1014 :=
  @extend_checked_chunks 3072 3136 983 31 1014 words3072
    count3072 rfl rfl (by decide +kernel)

private def words3136 : List ℕ := [
  0xc880000c880000c841610c841600c801390c7c139000010008f81cf07900000790000078c000078c000078800007840d305a80000000028099c02800003a8072004b065404a0728000072826f00000000000003009000300002aa0000212062400000700000120000011c000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3200 : Nat.count occurs 3200 = 1055 :=
  @extend_checked_chunks 3136 3200 1014 41 1055 words3136
    count3136 rfl rfl (by decide +kernel)

private def words3200 : List ℕ := [
  0x79c00007980a100001c10e0c0a900000a9057c00000c435d0370301000030000002020000181000000003ac1dc000016200000000a8c04c009804b009405203b800003fc00003f80000c80000099c0000288000047400004700000c940a5000011008dc0000000000000016d0000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3264 : Nat.count occurs 3264 = 1092 :=
  @extend_checked_chunks 3200 3264 1055 37 1092 words3200
    count3200 rfl rfl (by decide +kernel)

private def words3264 : List ℕ := [
  0x5606680d70cd837703ec05100000510000050000000000000380cec0380ce80370b980400668057017006e000006e000006d07a43da02a03d9000000000000000000184098025c098025c000025b0bc01440f5411900001180bf400e0bf400e000000d034400d00cc00c079c000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3328 : Nat.count occurs 3328 = 1139 :=
  @extend_checked_chunks 3264 3328 1092 47 1139 words3264
    count3264 rfl rfl (by decide +kernel)

private def words3328 : List ℕ := [
  0xbe41a30be41a309a811409a800800dc1130250053025000006ec2fe06743bf091800002cc0380b4c0370c480910ccc00001000000000000000002800000280b8402700000270000026000002500003c20000000000025f000025f006c25e000025d000030a08e039e07b4395087c000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3392 : Nat.count occurs 3392 = 1184 :=
  @extend_checked_chunks 3328 3392 1139 45 1184 words3328
    count3328 rfl rfl (by decide +kernel)

private def words3392 : List ℕ := [
  0x2ea00002ea000000000000e30af806e0d2006d0d200000d1c0000e20000000000000000e50bb42b4000028400002840e5028300001d7000000005b40000000000000026d0000258000023c00000000c0c0000c0800005a40000408334000001c00000d1000000000001b00b1c0a7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3456 : Nat.count occurs 3456 = 1216 :=
  @extend_checked_chunks 3392 3456 1184 32 1216 words3392
    count3392 rfl rfl (by decide +kernel)

private def words3456 : List ℕ := [
  0x9f01320000132000000000001f71064000000000009000000000342011827c01181ff00000000000000015c35e015c08c01d808c000006a003808b003408a04c4000028c25c000014a000000000000000000000004802302940000294000029000006f434d06f434d06f00000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3520 : Nat.count occurs 3520 = 1252 :=
  @extend_checked_chunks 3456 3520 1216 36 1252 words3456
    count3456 rfl rfl (by decide +kernel)

private def words3520 : List ℕ := [
  0x12800001240f0012035f01203bf011c24e0b3000000000000bdc0000000297000000000000bd000000007ac0000ad000002b400006540820f40000000000000001a0000000000002d400002d400002d3033c15508fc29a053c000003c29d000036600000000df42470b0024700f0133
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3584 : Nat.count occurs 3584 = 1289 :=
  @extend_checked_chunks 3520 3584 1252 37 1289 words3520
    count3520 rfl rfl (by decide +kernel)

private def words3584 : List ℕ := [
  0xfa0b84000000000000000000000000000000000000000000000000006a06a406900000000000000047c3ba00003ba03e800000543ce0fd402d000014f10e00de06780de02d4000090400000001f40000000000038008e800008e807700001e000001df00003cf00003ce0128000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3648 : Nat.count occurs 3648 = 1319 :=
  @extend_checked_chunks 3584 3648 1289 30 1319 words3584
    count3584 rfl rfl (by decide +kernel)

private def words3648 : List ℕ := [
  0xc302120ff8127012c2df04780000000000000000005540cb00002c4000000010b417a058024e058024d0000000000012f000012e0dfc19e000019d04a819d0f3000004842d40484000000011202f400000002fc0000000000000007a400007a42b001ac2b000002af107810604042ae
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3712 : Nat.count occurs 3712 = 1359 :=
  @extend_checked_chunks 3648 3712 1319 40 1359 words3648
    count3648 rfl rfl (by decide +kernel)

private def words3712 : List ℕ := [
  0x33400001680bd8168000013c108c2a50dac00000002530584000058445f064c45f000045e000045e000011608d40000000000079418d079400001e40bc03941e800000a1026c0da0e700d90e7031e0e6c0000e6c0000354000000004c0070000011c14f045008604500e1044c212
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3776 : Nat.count occurs 3776 = 1404 :=
  @extend_checked_chunks 3712 3776 1359 45 1404 words3712
    count3712 rfl rfl (by decide +kernel)

private def words3776 : List ℕ := [
  0xe82a50c6800002a8000000023d0000125000023c000011d00000ea00000000660000000000000002b00e5006c0000000089400009a842306d402109a4422000000000000790aec3f00aec0000ae8000000000000000c90d503c50d4c3c40c3002400000000dcc000000002600002ae
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3840 : Nat.count occurs 3840 = 1439 :=
  @extend_checked_chunks 3776 3840 1404 35 1439 words3776
    count3776 rfl rfl (by decide +kernel)

private def words3840 : List ℕ := [
  0x214060821408282130bcc43100004300c081980c0847807400f4046413a04600560738139000019c0b302210000412020c0ac0474147047400004e0000000000000002e900002e800f42070e1406d000040b000040a0ec40000a480000000000114c000000000003581790e781dc
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3904 : Nat.count occurs 3904 = 1484 :=
  @extend_checked_chunks 3840 3904 1439 45 1484 words3840
    count3840 rfl rfl (by decide +kernel)

private def words3904 : List ℕ := [
  0x90822a0e8c0000e8c04906980590604059030004e0d1c04d0df40860df0085000048d0b943ee035000c01a016701a00a4009442200903510884351000000000000d002ec03a01bc000106c0ed106c0ed10680970e18000000000000000000000000090c00000002f70ba840201a4401
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count3968 : Nat.count occurs 3968 = 1533 :=
  @extend_checked_chunks 3904 3968 1484 49 1533 words3904
    count3904 rfl rfl (by decide +kernel)

private def words3968 : List ℕ := [
  0x57807306c80000814000054c000054c118000011803880000000000000030c02dc384000000000000000000000000017c0000054000005300000b20bf4000041830302b800009c01ed09bc1ed00000000ef815d0dac2eb0ef42eb0ef014700002ea070000007003c206fc25d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4032 : Nat.count occurs 4032 = 1571 :=
  @extend_checked_chunks 3968 4032 1533 38 1571 words3968
    count3968 rfl rfl (by decide +kernel)

private def words4032 : List ℕ := [
  0x2903da0a840000bc0369046000002dc3f00c8c0000f9837c09100f700002de08ac2de00002dd06cc00006c80000024000000000004f42b600002b6086c0340c6403401d4290074c4bf0f280000f241cf09100d20e5c414002841408704130870000052c000107c0000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4096 : Nat.count occurs 4096 = 1616 :=
  @extend_checked_chunks 4032 4096 1571 45 1616 words4032
    count4032 rfl rfl (by decide +kernel)

private def words4096 : List ℕ := [
  0xe6400004241ec009c00000004ae052041000fc41009f840f0f4c00e06ec000000010a000012a00000dc0000215000021500000ac000046800004670dc80000dc800001d40000f680000f680000b740000b7400e0000000013443501340000130000039800000401c100400000bb4000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4160 : Nat.count occurs 4160 = 1655 :=
  @extend_checked_chunks 4096 4160 1616 39 1655 words4096
    count4096 rfl rfl (by decide +kernel)

private def words4160 : List ℕ := [
  0xa831d0b3c369069003712dc27a0000091044c2d70378000029c0e3089c3080000487113816c01d00c301d020901cc20901cc1b60af03ef0aec0000aec0000ae82820ae428200001a50f640d8000033e00000f40d04287000000000001da0000000038400002a41a800003210000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4224 : Nat.count occurs 4224 = 1702 :=
  @extend_checked_chunks 4160 4224 1655 47 1702 words4160
    count4160 rfl rfl (by decide +kernel)

private def words4224 : List ℕ := [
  0x9b008b024c0a10f200a101a80a00b2409f0b242270b200000b20075047815a003400010bc00000c40bb01a400001a00900000053000002903f802903940810064080006400000604dc0b8c3b700001f9000041e05583860d8400005400000c7800005a800006e800002ac00000a8000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4288 : Nat.count occurs 4288 = 1750 :=
  @extend_checked_chunks 4224 4288 1702 48 1750 words4224
    count4224 rfl rfl (by decide +kernel)

private def words4288 : List ℕ := [
  0x2bc00002bc00002bb0ab009904ac09905f01f2023c0000000086014c00005840000a44000066400002282f10c3400003a81660a8c50f0e4407f0b6407f032c00000004b7000048d00004c3000030e00005090784267078049a0780324000032303d410400001c800804360180000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4352 : Nat.count occurs 4352 = 1795 :=
  @extend_checked_chunks 4288 4352 1750 45 1795 words4288
    count4288 rfl rfl (by decide +kernel)

private def words4352 : List ℕ := [
  0x4440000ae409209d812909d449a0ab436f0ab000000000000010000000c10700003a600003a509984cb0a5c4440000444000000005a800010a00a407a00000000117023c2a50000000000003b000003b000003a030403903b000003b000003ac00003ac00013900000a9400000003a3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4416 : Nat.count occurs 4416 = 1834 :=
  @extend_checked_chunks 4352 4416 1795 39 1834 words4352
    count4352 rfl rfl (by decide +kernel)

private def words4416 : List ℕ := [
  0x2e10f442e10000000068835300002770e1400000004070acc407000040609c40a710ac16010a80d10f9c00002d800002d40000a70000000000006b01b3047c0320000179000000002ac00003f000008e83cc00001920a445100a44229032419a03200dd0a0c24904442ab
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4480 : Nat.count occurs 4480 = 1877 :=
  @extend_checked_chunks 4416 4480 1834 43 1877 words4416
    count4416 rfl rfl (by decide +kernel)

private def words4480 : List ℕ := [
  0x6ec4880b9843a053c19a026c00011e000000001ea000004e000000000001c400002120a3821100000000b480000b44000055850e0770291041416c134c25906581a802a809602a82f0070c000000043100d000000d00b7122c2e70504319000024b0168078000000000000000000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4544 : Nat.count occurs 4544 = 1919 :=
  @extend_checked_chunks 4480 4544 1877 42 1919 words4480
    count4480 rfl rfl (by decide +kernel)

private def words4544 : List ℕ := [
  0x35400003540000000000000000000784ce00003b102a43b10000256017024a0b300130b9c2550b980b20d3c2530d6c1be0d6c0f504900f500000f4139852f0000096000004110dc040000000013e40000000000027c04c102c1620b502ad00005250000525014c07e07081820704182
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4608 : Nat.count occurs 4608 = 1965 :=
  @extend_checked_chunks 4544 4608 1919 46 1965 words4544
    count4544 rfl rfl (by decide +kernel)

private def words4608 : List ℕ := [
  0x120000011c2d612880ec0e500000e4c00000002390c6010c0c600110c5c10b142c10b0ce82ef114800005bc00004482c706480000648000000000612542de1250153067015200000e10fcc23001f005f01f006b000006b00002a112740000b70133065804305bc2750a4800003e8000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4672 : Nat.count occurs 4672 = 2014 :=
  @extend_checked_chunks 4608 4672 1965 49 2014 words4608
    count4608 rfl rfl (by decide +kernel)

private def words4672 : List ℕ := [
  0x234000068400000000000d000000da004808dc0480000047000040f10481630c88163108c0a8108c24a08f02490ac02fe12242fe12241ad00001ac09d81ac09d446c0e540000e542dc00004df000038d03ac374009c34c009c34c07642b70b782b600d826204e826101341760134176
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4736 : Nat.count occurs 4736 = 2067 :=
  @extend_checked_chunks 4672 4736 2014 53 2067 words4672
    count4672 rfl rfl (by decide +kernel)

private def words4736 : List ℕ := [
  0xd5c0f600004a00d3400011a8403046423910bc23902d021805900ce05903b7058c000058c30d000051a0000000136400006a0093035401b000004001c44e400001e303dc1e21464291000000012e000000a00d700140d600003e30ba81630fdc07e00bc07e023c07d017826f01782b3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4800 : Nat.count occurs 4800 = 2118 :=
  @extend_checked_chunks 4736 4800 2067 51 2118 words4736
    count4736 rfl rfl (by decide +kernel)

private def words4800 : List ℕ := [
  0x1311174000141800012e850a12e822d000022d000022c0ac43ab0ac01000748000074800000003b103080000000089000001a00000190000019000000007482a004980000498224049422400dc2230000222000000000001a8094400003401c806242fd03d40f805e80f805e8035
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4864 : Nat.count occurs 4864 = 2161 :=
  @extend_checked_chunks 4800 4864 2118 43 2161 words4800
    count4800 rfl rfl (by decide +kernel)

private def words4864 : List ℕ := [
  0xd80000ebc0000bb00000eb858a0000022000002200000210000000052400005240000b480000b483920b4400006582ac0658269065426901ac26800000b700000b7169c0b6169c04816980b5169807c000007c000007b056c092056c36d02042c802040ec02000b700000eb0078165
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4928 : Nat.count occurs 4928 = 2208 :=
  @extend_checked_chunks 4864 4928 2161 47 2208 words4864
    count4864 rfl rfl (by decide +kernel)

private def words4928 : List ℕ := [
  0x1c4000000014712141e4046422c0000479056c4780000000000051d10ac51d1198000119800007fc2f00430000042c000042c34c0000276000034b00fc00008f43a80e08452026c0000e0453104f01d400005ad000000007ac00010a40000d5c0000d5c0000d580000ba01f90d54000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count4992 : Nat.count occurs 4992 = 2249 :=
  @extend_checked_chunks 4928 4992 2208 41 2249 words4928
    count4928 rfl rfl (by decide +kernel)

private def words4992 : List ℕ := [
  0x21c0000000528000041608ac43e0d9c189000026900004250000000057c0000578000057834500000000000000072c2380f885a200c42c1000029208604dd00004dd000000007b8000000023400001c910f8233022c49e165800000002a7000000016f800007a4000030400001c4000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5056 : Nat.count occurs 5056 = 2285 :=
  @extend_checked_chunks 4992 5056 2249 36 2285 words4992
    count4992 rfl rfl (by decide +kernel)

private def words5056 : List ℕ := [
  0x8a82bc08a82bc08a4202014c262014c1d501480eb04901a600000000ef42c1000014900001b50a685d900000c100005d7011453401145d60110000114849e114811f009c11f06f811e05680000bcc00000000b80b801d000001cf000054e000008e00001290cf01291164128000006d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5120 : Nat.count occurs 5120 = 2334 :=
  @extend_checked_chunks 5056 5120 2285 49 2334 words5056
    count5056 rfl rfl (by decide +kernel)

private def words5120 : List ℕ := [
  0x12b03610000370034017e04ec17e0430322023c4ab023841c030003f0d9403f0d5003e10084fd076c5770844577084457608400000e0c1430e0803100004cd0000129055c129066843101b45ff0bc45a70bc40000bc01470f0400009341af010042e010054a017400008b000008ac000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5184 : Nat.count occurs 5184 = 2389 :=
  @extend_checked_chunks 5120 5184 2334 55 2389 words5120
    count5120 rfl rfl (by decide +kernel)

private def words5184 : List ℕ := [
  0x3ac0000000000000033e000031800001d212980000f20000113000008701f70000199000039c00002b000000000000000066c14f000014f16604db0c240000000184044405b000000011c000003d820203d822003d4220031c02b00c01e6072c1e6072c1e50bbc1e400000000be85c8
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5248 : Nat.count occurs 5248 = 2429 :=
  @extend_checked_chunks 5184 5248 2389 40 2429 words5184
    count5184 rfl rfl (by decide +kernel)

private def words5248 : List ℕ := [
  0x8980000b5c2f70d182f60ed45ec0ed45060ce450612e450501045040104622010000014f060a001060a00006090000097041c1570000157000047400143dd0e0c103000004500000f500541a1005000000000000d00000003c197003801a0108196010400000000de11c45e70000024
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5312 : Nat.count occurs 5312 = 2478 :=
  @extend_checked_chunks 5248 5312 2429 49 2478 words5248
    count5248 rfl rfl (by decide +kernel)

private def words5312 : List ℕ := [
  0x19000244cc10f402d04f03660c184fd031c4fd09ec45b01c400001c400016b423300f815d040c09c021415502140b202100b100d40e3000022302a837101cc324000032405ac323044820b000020b07f01ab124c37e0d5c369092c4d6009c000050024007f800008d400008d4000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5376 : Nat.count occurs 5376 = 2532 :=
  @extend_checked_chunks 5312 5376 2478 54 2532 words5312
    count5312 rfl rfl (by decide +kernel)

private def words5376 : List ℕ := [
  0x26c0f4000013b000055910c8000066c00000685ce14dc56608e4128034847608e047608dc00008dc21208d8382104400009c01e609c002609bc4690df4000000000012cc15212c811e153811e03f40000270304120c20206e4226000000002981861864185000000000005dd000055e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5440 : Nat.count occurs 5440 = 2580 :=
  @extend_checked_chunks 5376 5440 2532 48 2580 words5376
    count5376 rfl rfl (by decide +kernel)

private def words5440 : List ℕ := [
  0x16485b712c85b6158c5b50e78000068800006882f206841dc01d823d06802f0044c1ee067c38506780dc050051b063453e0f0042f0e4c000068800008dc0ca15dc21f0820595000001f000026a027c27a027835309683c009683bf096431a096459709604590f1416311d407007b430e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5504 : Nat.count occurs 5504 = 2638 :=
  @extend_checked_chunks 5440 5504 2580 58 2638 words5440
    count5440 rfl rfl (by decide +kernel)

private def words5504 : List ℕ := [
  0x18e0f8818d0edc18d037400003701850c24000196429200002921158107115408711540bb09980bb00000ba0f982eb06a00000000000085c313088049319684920b780000a5000009a000009a04b40e4800e02c000e17a000d0fb800c042c000000004b053c042053c36e00005b7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5568 : Nat.count occurs 5568 = 2688 :=
  @extend_checked_chunks 5504 5568 2638 50 2688 words5504
    count5504 rfl rfl (by decide +kernel)

private def words5568 : List ℕ := [
  0x28c000028c492028856102482800b1427f094c000039c02b000000010b40000000356074c10e016014e016014d015c26c00fc26c00f804200003d603d01290a781290a780000a7400009dc15301c8000197c331093033100e005b033c0230000444194851b04b82c0187812a187835e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5632 : Nat.count occurs 5632 = 2741 :=
  @extend_checked_chunks 5568 5632 2688 53 2741 words5568
    count5568 rfl rfl (by decide +kernel)

private def words5632 : List ℕ := [
  0xb0c0441064044197c2f903c438b000069b07bc0df0d200210d200de00e80dd00001d40000510045c38c071c38c07180000000000083c0000b240000b200000b206470b1c0000e7400007b8000115c003115800301d03490000000000027401f84c7008c000000028500004380290000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5696 : Nat.count occurs 5696 = 2786 :=
  @extend_checked_chunks 5632 5696 2741 45 2786 words5632
    count5632 rfl rfl (by decide +kernel)

private def words5696 : List ℕ := [
  0x12000006200004910c343d3000050e099450d03c822d105022d04f02d007202d000002cf057427500003720e4008903ec00509c01f910f4490000048f0fd80c1000017400004a1018810900000e10bb40000be80390a8c000000003b04c403b03bc03a0000000060c0d0060865a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5760 : Nat.count occurs 5760 = 2835 :=
  @extend_checked_chunks 5696 5760 2786 49 2835 words5696
    count5696 rfl rfl (by decide +kernel)

private def words5760 : List ℕ := [
  0x98451008047e009447e12b42b2146454a14602131798000156800000000000cf4000013c04407885d71a1021700c411204201110bd4111000011000000ae03b4000032c158047c140156c13f0000000168c38105a853d0f6c4921a1407f11881d5118800000002650000392172c000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5824 : Nat.count occurs 5824 = 2885 :=
  @extend_checked_chunks 5760 5824 2835 50 2885 words5760
    count5760 rfl rfl (by decide +kernel)

private def words5824 : List ℕ := [
  0xe1c04c0e1804c0cfc04b0240527197437507740000770000000000005742f700000e30aa02f6010c1f00c4433b0000000047460000ac20e046020e000033f0208000062c0e3055436405501b10550048054c000149024a09c813100001310000130000012f000000000005100000451
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5888 : Nat.count occurs 5888 = 2932 :=
  @extend_checked_chunks 5824 5888 2885 47 2932 words5824
    count5824 rfl rfl (by decide +kernel)

private def words5888 : List ℕ := [
  0x5fc3ef07d03ef1114000013400000003d9095c01800c8470004807e000000a000007d14a8041000000000006b910b046210ac15500004a319f8000000041405105710e685160e643eb00000bb07940bb09a80ba000000018e039218dc587111c1c10fcc00000000000e200ac0e200ac
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count5952 : Nat.count occurs 5952 = 2979 :=
  @extend_checked_chunks 5888 5952 2932 47 2979 words5888
    count5888 rfl rfl (by decide +kernel)

private def words5952 : List ℕ := [
  0x1ba44c603a001203a035007801d0000050e0cbc6d000003ec00003ec16e01c1000005100000000d7859a0c883fd067c32f14e034a0c240000c241c60ed015f000015e05d808d0b1421c039800003940000b50000013000007e81820620393061c4eb000004100000410000040153c114
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6016 : Nat.count occurs 6016 = 3028 :=
  @extend_checked_chunks 5952 6016 2979 49 3028 words5952
    count5952 rfl rfl (by decide +kernel)

private def words6016 : List ℕ := [
  0xfb43b113d43b110e453e007c53d0a705a2012866b012836c012436c012036b0ebc36b16dc1a91990332073c000073c000073851301f400002d40000f1c6521a4c16e000000000001590f8815911c41581798000005017a1794000178426900003f606343ce00000a000002f018a44c6
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6080 : Nat.count occurs 6080 = 3080 :=
  @extend_checked_chunks 6016 6080 3028 52 3080 words6016
    count6016 rfl rfl (by decide +kernel)

private def words6080 : List ℕ := [
  0x127c00000000000ddc6ce03a8578067c577067823e09c442b000042a0000575097c12608a806c0268000000037e000037e191c01100bc43d140c26811e06f214406f216f009d07c46f016ec19a177839504cc1a3026400002640a400480a30000115000061108542f30158045015428c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6144 : Nat.count occurs 6144 = 3133 :=
  @extend_checked_chunks 6080 6144 3080 53 3133 words6080
    count6080 rfl rfl (by decide +kernel)

private def words6144 : List ℕ := [
  0x2281ca01983df00003df0b7c15207b4053107015115340f10acc5eb14500000aa00870aa02890a9c00003806cf038008e037c00017cc4f817cc0000d400000d404270d3c000183c000183853500000730000073000007207f8000090c640092400017e811017e4110000010f0000335
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6208 : Nat.count occurs 6208 = 3182 :=
  @extend_checked_chunks 6144 6208 3133 49 3182 words6144
    count6144 rfl rfl (by decide +kernel)

private def words6208 : List ℕ := [
  0xce409d1cd06390bfc4f31094000000000012880000000000012000000242da0000000096046f1098000000017200005f516f06de16f000016ec06603d406c112c2340af40000620149000021e03f400003f000014cc4e9050825b03c024315f41d8000031004540a41b500a4022c0a3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6272 : Nat.count occurs 6272 = 3228 :=
  @extend_checked_chunks 6208 6272 3182 46 3228 words6208
    count6208 rfl rfl (by decide +kernel)

private def words6272 : List ℕ := [
  0x7a823d09242f30c0812b0c0806e047c6e7047c06404780640e200630e2014e10fc14d089014d10f800010f41ed04580000000000185c000035462903540001cec3b31ce8000002400000242cd040c11e06f011e06ec0e1195c05a00c43dd00003c9131c2fe011419601142fd000023c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6336 : Nat.count occurs 6336 = 3282 :=
  @extend_checked_chunks 6272 6336 3228 54 3282 words6272
    count6272 rfl rfl (by decide +kernel)

private def words6336 : List ℕ := [
  0x9c15f016c21c016c21b016818411a04090be03180be000010002ac000007d12d407d00000db00006760000000028812d045812d045822a02103850210385031461203103f903105ab06a430c08f819f08f43e108f43e1053056400003270c581cb063c1ca00000b8188c0b71b500d5
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6400 : Nat.count occurs 6400 = 3338 :=
  @extend_checked_chunks 6336 6400 3282 56 3338 words6336
    count6336 rfl rfl (by decide +kernel)

private def words6400 : List ℕ := [
  0x5900501d803670ea800017140000f8800012884e51288636064c0000f740000fe406901c42e600002e50a501b900005c907f82e807f402c103427d00ec14500002f007fc1d10000000000028316f81cb09d026e001826e0e7026d174826c0000077000007700000760000160150c160
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6464 : Nat.count occurs 6464 = 3387 :=
  @extend_checked_chunks 6400 6464 3338 49 3387 words6400
    count6400 rfl rfl (by decide +kernel)

private def words6464 : List ℕ := [
  0x7d86bb0000000095803509b031b09b037909ac60f0e2425d10383800000053000037f181402c16a402c00380b700341ae00002d60014088000008806a808708f0000023462c056c00006d42a80b88069175007a06186d50b50021000024900004480cac36a00b836900b83690000368
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6528 : Nat.count occurs 6528 = 3440 :=
  @extend_checked_chunks 6464 6528 3387 53 3440 words6464
    count6464 rfl rfl (by decide +kernel)

private def words6528 : List ℕ := [
  0x19f0ac019e0f0c19e052419d135077a05a819005a81901ca018f00bc18f0d4007c0c102c80d3c2c710cc11c00004a209ec0000a30000000000019881f902780000dcc0000d201b5172c13b059013a04241ff172430c00001f3010c1e7010804c0b3800018c800015e8000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6592 : Nat.count occurs 6592 = 3490 :=
  @extend_checked_chunks 6528 6592 3440 50 3490 words6528
    count6528 rfl rfl (by decide +kernel)

private def words6592 : List ℕ := [
  0x1b4030c2f6000045a1a4c3991a4c1fe02281d91c0406b0ae45b80df833a0df41210df42d50df042e0df042e00280000a982eb0a9819f0a9400000000980110098010c0970b384100b382630b340be171c3c51410000132c15606bc5f212c800012c400019bc00019bc0000414019
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6656 : Nat.count occurs 6656 = 3544 :=
  @extend_checked_chunks 6592 6656 3490 54 3544 words6592
    count6592 rfl rfl (by decide +kernel)

private def words6656 : List ℕ := [
  0x91a5831004ac79d04a800004a8000199c42408e035408dc29108dc29108d807f03ac30300003451af834518e431e099031e000026b1bf8409003c000000000001f4000000014a18b014a086838f19f42cf1e4c143000018415ac0de000002703f44c103f400003f06fb1c041c1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6720 : Nat.count occurs 6720 = 3595 :=
  @extend_checked_chunks 6656 6720 3544 51 3595 words6656
    count6656 rfl rfl (by decide +kernel)

private def words6720 : List ℕ := [
  0x7700c007700bf00646aa00646a90ac05e20b242c0000000000004a303487b4034836c000036b017036b17bc68a0af477314285f614286a111f41f40e341f314b41f314b01f214b01f2084435500000530c84053038805201907cc0190000081c78d0a9c4b117cc00000001261dac17b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6784 : Nat.count occurs 6784 = 3651 :=
  @extend_checked_chunks 6720 6784 3595 56 3651 words6720
    count6720 rfl rfl (by decide +kernel)

private def words6784 : List ℕ := [
  0x524226135c0ca06ec00006ec01806e801806e401700000a2022424302a42421564241000067b05dc00a000000a0000009040c0371ea43a30ab03a316603a200002b500006700f606a500b435c00b000003ac1ee00001ed00001ed00001ec11c815f00001b000001af00001af1c380c0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6848 : Nat.count occurs 6848 = 3701 :=
  @extend_checked_chunks 6784 6848 3651 50 3701 words6784
    count6784 rfl rfl (by decide +kernel)

private def words6848 : List ℕ := [
  0x113121c209121c79b04e478404e470904e04ed000c43e00407ef074803f083c1ac083800008380000d1800016a0000003c27f000000010f000010ec00002f40000d501bf0d5074d05ac098101063f1010000100c1730140173014017202ec42e0d203110d200000c3401008b456a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6912 : Nat.count occurs 6912 = 3753 :=
  @extend_checked_chunks 6848 6912 3701 52 3753 words6848
    count6848 rfl rfl (by decide +kernel)

private def words6912 : List ℕ := [
  0x190076019006b018c7d5018808f048c26a035c0b007c408707c0079137c0790f4007800c80f700c80f600c43bd0a340000d7c0000b646d500003c0088c3bf0db40a003807750db07750acc2ab04980e70a443a20b4c40a000049400001a6000002a012402a09b802900003ff0bf8647
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count6976 : Nat.count occurs 6976 = 3810 :=
  @extend_checked_chunks 6912 6976 3753 57 3810 words6912
    count6912 rfl rfl (by decide +kernel)

private def words6976 : List ℕ := [
  0x3481090edc3800edc37f0ed86ab007421c000021c000021b11d823b000015b00003cd13903cc08f4256000025602241ee0000369156423800002380c0040114145fe14144100000312000015a00004ea08384e908384bb083400003d014112246fa05786fa057800000005b00ca0076
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7040 : Nat.count occurs 7040 = 3861 :=
  @extend_checked_chunks 6976 7040 3810 51 3861 words6976
    count6976 rfl rfl (by decide +kernel)

private def words7040 : List ℕ := [
  0x2a81bb0000219035c08e035c000035800011ec382017c000017c000017871101780000e1832f0000797000000f000000e0ba447b09881600000160000076e050032600006a81ff40001ff40001ff062c10c80d512842f607a800000000dc0b3c0000b3c2351ba40000cb00fe0ee4000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7104 : Nat.count occurs 7104 = 3906 :=
  @extend_checked_chunks 7040 7104 3861 45 3906 words7040
    count7040 rfl rfl (by decide +kernel)

private def words7104 : List ℕ := [
  0x5b801a11488321d9448f071416f1f4800013b800001f075101f075401ec0000838056083805608340eb21087ab15a018e0c6c0e511780000cb00f70acc000070801014541bb0d1443013887d602507d50c6c3b40adc1680adc2bb1a9429600202950000000000000f083400f083400e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7168 : Nat.count occurs 7168 = 3962 :=
  @extend_checked_chunks 7104 7168 3906 56 3962 words7104
    count7104 rfl rfl (by decide +kernel)

private def words7168 : List ℕ := [
  0x6646f60fb81a71e387921fdc0001fdc1d51fd8000087c0000878354087852114545a1057c0000b542210afc16401b000001b011d01ac00001ac00001a832c01a432b15cc00003d80dd03d40001c3c0000ee822a0000000037c23105b40a40c203fa00004db0d104da000064b0bd80dd
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7232 : Nat.count occurs 7232 = 4012 :=
  @extend_checked_chunks 7168 7232 3962 50 4012 words7168
    count7168 rfl rfl (by decide +kernel)

private def words7232 : List ℕ := [
  0x3c0107078c3a90788000026444d0b7c49c03401730cd473f0cd01a911b426408dc81f029c715000043e128400000000000c882be0c883bd0c844ea19d821c022034818240ef01c808113240810e8808015c407f1eec07f10c807e10c807e052807d052800017d019017d018f0fbc264
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7296 : Nat.count occurs 7296 = 4070 :=
  @extend_checked_chunks 7232 7296 4012 58 4070 words7232
    count7232 rfl rfl (by decide +kernel)

private def words7296 : List ℕ := [
  0x18685ea000000000000ae06e40ae09080ad10a000004682bd000000000000000e205170e201a80e1c3fb000077e0fdc85f0fdc34609fc673065c5230000522000051509742eb09742eb038c2ea038875f031c84f031c4c3031832b031832b152c3e617e036703c801703c436603c41d2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7360 : Nat.count occurs 7360 = 4123 :=
  @extend_checked_chunks 7296 7360 4070 53 4123 words7296
    count7296 rfl rfl (by decide +kernel)

private def words7360 : List ℕ := [
  0x152c0b2120c000203c439058c12107e057318d0409083040920480361bcc313065c30f0b68000000000006c000006bc4b90b784b808d82430f241670f2089205003a30a500000a5030e1aac0a31aac0a21aa800016780000000000000021f190401b0fd001b076401a0000572186c71f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7424 : Nat.count occurs 7424 = 4175 :=
  @extend_checked_chunks 7360 7424 4123 52 4175 words7360
    count7360 rfl rfl (by decide +kernel)

private def words7424 : List ℕ := [
  0x2fa0000048094833e0b4c27c0b486320b307d20b2c7fb08300000830000082c0000000863000000010e459310e402f12bc0590f886010f881010e503d50b704a4069033f041c25c129825c02ec2d302ec32c0aa002d1b6422201b811b1b2411a07e040507dc40515b819f19180b2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7488 : Nat.count occurs 7488 = 4231 :=
  @extend_checked_chunks 7424 7488 4175 56 4231 words7424
    count7424 rfl rfl (by decide +kernel)

private def words7488 : List ℕ := [
  0x8b2000013a17dc1b400002af00002af0b142ae0c0c4ce0c0c4ce15c0326000078d06803520680643067c23506783d104c44a6147c67f1ed067f220c10d0724000174400017443d6169403f13cc3d51af847004cc12404c8124060806f0000123000012200001210a5c1210a586a0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7552 : Nat.count occurs 7552 = 4285 :=
  @extend_checked_chunks 7488 7552 4231 54 4285 words7488
    count7488 rfl rfl (by decide +kernel)

private def words7552 : List ℕ := [
  0x21c187042800004240530c0c1c50fe01c500005e10da875a0da80480000048000079a0f34799000074f036c00009cc00e1c7c35814041e01ab000000b85ca00b414700001470b902050cfc2e0190864619080de00002120a640d307380d20b8c4d8079404d00004d7059c7a900003d0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7616 : Nat.count occurs 7616 = 4338 :=
  @extend_checked_chunks 7552 7616 4285 53 4338 words7552
    count7552 rfl rfl (by decide +kernel)

private def words7616 : List ℕ := [
  0x81e000081d079437d179865e15a0000159c87017901d1008086f00640000d7c303133c19b039018c1ef400005300e910e80e914b01f903781f900001f81f941792298179075c0c507586bf00106be14f423c05f856002684070000291081028a080c3e2032400003b40001fbc30b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7680 : Nat.count occurs 7680 = 4393 :=
  @extend_checked_chunks 7616 7680 4338 55 4393 words7616
    count7616 rfl rfl (by decide +kernel)

private def words7680 : List ℕ := [
  0x1aa403d0000085070808505344da0b0c2490ba8248017824800c8052028c000028c000028804c00000001cb41941cb015a13a838601803fc01800d6017c755017869b04780000484297048488e04807c621a07c6219c4c3192800024243cd00001091db0109080010807fc000000081e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7744 : Nat.count occurs 7744 = 4447 :=
  @extend_checked_chunks 7680 7744 4393 54 4447 words7680
    count7680 rfl rfl (by decide +kernel)

private def words7744 : List ℕ := [
  0x1f241b218e024c07646e3077018b077018b076c18a076c912111090600007cb140c38809dc8c709dc7ea01a01dd00001110a281100a280000a240000a202a6118c0d600001481030000000000000007ff13d073c049c0a601980a619100a509e468a0c7c29a1adc29a09142990000000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7808 : Nat.count occurs 7808 = 4500 :=
  @extend_checked_chunks 7744 7808 4447 53 4500 words7744
    count7744 rfl rfl (by decide +kernel)

private def words7808 : List ℕ := [
  0x1170178116c35b11682d301782d314e830322a440122a4401199c000229c1b301481b3014841301443f6014043b00002460fc800002b800008d417f030c47606588a6149c03712a807c004020a0e6c2e500000001ddc0d10520420000019f07640620d1402a0d146ba0ccc2280584000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7872 : Nat.count occurs 7872 = 4556 :=
  @extend_checked_chunks 7808 7872 4500 56 4556 words7808
    count7808 rfl rfl (by decide +kernel)

private def words7872 : List ℕ := [
  0x13c00012fc0000b186821c4400014785a202704250d7c3ff09f05971890757000000008742a11f140d50e383212144320232054d005c7810b5c1bd17d437814fc5070bc800014f81f10b481f107b400000000e20000008047400804740070470000086c10508680310ed838a0054389
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count7936 : Nat.count occurs 7936 = 4610 :=
  @extend_checked_chunks 7872 7936 4556 54 4610 words7872
    count7872 rfl rfl (by decide +kernel)

private def words7936 : List ℕ := [
  0x80c2f409fc2f409fc0a309f8537218c537218c08a1e50419038c0000440000000000009ac24109ac24115bc1e9105c01d1a0c19e1a0c19d1a082c004a82c01a0451c159451c24a81591238159110415800001080a6433e03387a2033808603e800007fc0e907fc4f400000c204240c2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8000 : Nat.count occurs 8000 = 4667 :=
  @extend_checked_chunks 7936 8000 4610 57 4667 words7936
    count7936 rfl rfl (by decide +kernel)

private def words8000 : List ℕ := [
  0xc4424508a82450c4045c0c3c7011d703920e1415b0178499047c3bc04781ef0474550047429e19b40a4029c3c905a436c1cb01cd0ce816f1b3414d114c12905f415021940901c18860054c7851054182032853703247ec04287ec00f000000f040700ec190022440602205350810534
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8064 : Nat.count occurs 8064 = 4730 :=
  @extend_checked_chunks 8000 8064 4667 63 4730 words8000
    count8000 rfl rfl (by decide +kernel)

private def words8064 : List ℕ := [
  0x16481960ff428406ac28319a406101645a7077c5a7077c3400000340037433f12c04b524d400509ec2af22242ae18f824d005824c0058000000027b047c27b0478783047800001f000023040b00ea40af088c23e0288514028851419bc126033c5120a38291021014402102bd0c48246
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8128 : Nat.count occurs 8128 = 4789 :=
  @extend_checked_chunks 8064 8128 4730 59 4789 words8064
    count8064 rfl rfl (by decide +kernel)

private def words8128 : List ℕ := [
  0x49c654000012a0e6c064000006300b80a1007c52e00788930b64215000000016ec44d081459407b069007b027507ac52c07a85022338501017435b09186b201c40890a9806d0000003188c003043013a06dc35606dc35503dc3a20b1800f009400e0a385cb0ce45cb22dc00022d8094
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8192 : Nat.count occurs 8192 = 4847 :=
  @extend_checked_chunks 8128 8192 4789 58 4847 words8128
    count8128 rfl rfl (by decide +kernel)

private def words8192 : List ℕ := [
  0x4588070454206045427006587d308c01e31c7c0001bd84331c784c318402c500300420030112183822c07a422c0df4000021c1c904e81c804e85c101a05c10ca097e0c7c0b109a40b1094c03a00c0379146836b146800014643db0cc054500e42a1085445615d49380538000053803c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8256 : Nat.count occurs 8256 = 4907 :=
  @extend_checked_chunks 8192 8256 4847 60 4907 words8192
    count8192 rfl rfl (by decide +kernel)

private def words8256 : List ℕ := [
  0x16d84611b941d71b901d600002de01c47af1a1444b0f9044b07040361d446151d448451d800e21d800e117d432703b017e00bc00013081d312605461ad82c01b901c323bc1c300001c202e00c61c8057218f80e60b3434a0b34189003818801c053201bc531054003a242c0c00458000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8320 : Nat.count occurs 8320 = 4967 :=
  @extend_checked_chunks 8256 8320 4907 60 4967 words8256
    count8256 rfl rfl (by decide +kernel)

private def words8320 : List ℕ := [
  0x169048c021018c052818b1b603b600009d215e042815e07120c3c3c0228c3bf11bc0411b284770d9007d00006d3046c0f20c98117129c2e20b0c19c0b0c1371b2417900002141f5059b019859b0454012007401100700a200ac41603c456e000059000000000c2802e0c2802e16dc02d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8384 : Nat.count occurs 8384 = 5025 :=
  @extend_checked_chunks 8320 8384 4967 58 5025 words8320
    count8320 rfl rfl (by decide +kernel)

private def words8384 : List ℕ := [
  0x400c1000507ec7a507e85db069425c065022610680a101f07c91c98000052016f0520254012c14e065014d0650000064c04724202bf0ea86e900000000a9c17f0a9817e15246cf04186cf05a06ce05a0986036891b0364000087c9440a8458610780000bc800003e46fd1c7c114
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8448 : Nat.count occurs 8448 = 5081 :=
  @extend_checked_chunks 8384 8448 5025 56 5081 words8384
    count8384 rfl rfl (by decide +kernel)

private def words8448 : List ℕ := [
  0x15e0000079013a1c584e90d9c4e90d9c4e801f03d30c283d30c28078097c078097c07709782f315545c500003d3000020100000a80b8834504583450e704670df053d0e6c00014b85670c201f6015400009a03be0044000043442718841a8178c19f00003360000335000091b03c8519
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8512 : Nat.count occurs 8512 = 5135 :=
  @extend_checked_chunks 8448 8512 5081 54 5135 words8448
    count8448 rfl rfl (by decide +kernel)

private def words8512 : List ℕ := [
  0x15b400013e017920fc7460ff00e902540e9025000001043b70654181065418003ac48503ac2131c044840ba812a0cec8310e7c74f10140fb0de423508a46260bf0594246878f073058b202c0001bfc8e41a740b215f88e315f8371000047004e000000001960000055000002e017c000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8576 : Nat.count occurs 8576 = 5190 :=
  @extend_checked_chunks 8512 8576 5135 55 5190 words8512
    count8512 rfl rfl (by decide +kernel)

private def words8576 : List ℕ := [
  0x24c000024c2da02482da069c66c000000020004ba161436a01d036a01cc1cc0e001cc000021d0fdc1b009ac3810fd80490000858136c2910e702910f080000c440f907600f909e40f811886d20268607152c5520100768010099c137407b0de8049136c5ae00000e600000cc0a9c34c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8640 : Nat.count occurs 8640 = 5246 :=
  @extend_checked_chunks 8576 8640 5190 56 5246 words8576
    count8576 rfl rfl (by decide +kernel)

private def words8640 : List ℕ := [
  0x195c37300001ae010c21500005f00fe846812700e100f44bd00f44bc04040001ab0a050000014000001410b401310b422a025400006d400000d02e700cc000198c30012000f710400d10db40d01d9401014500f500000f40ccc85900001170138537013853701343ae01342740130274
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8704 : Nat.count occurs 8704 = 5300 :=
  @extend_checked_chunks 8640 8704 5246 54 5300 words8640
    count8640 rfl rfl (by decide +kernel)

private def words8704 : List ℕ := [
  0x7705c6105463910502a700002a7091c3e1115031016e846a13384691338000133463512a836812a48cf12a4192000041426243d626242ee00007800f3c608000007a062007a1234079194007800002bc000000000002691b505c40f0860b282834b00dc34a1aa86250904096124c000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8768 : Nat.count occurs 8768 = 5354 :=
  @extend_checked_chunks 8704 8768 5300 54 5354 words8704
    count8704 rfl rfl (by decide +kernel)

private def words8768 : List ℕ := [
  0x11bc29711bc90d0e482de17642f2033451815e84c306141ab15686bf0d9c2510ccc78e14c83a217a424a0fb424a0f9828e0cac67e000045a1d3c1e708900ac08901bf073407300003ae26dc16e00c401d00c010501bc44202384410f045d907840001a000000a885f909c41e408b0818
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8832 : Nat.count occurs 8832 = 5414 :=
  @extend_checked_chunks 8768 8832 5354 60 5414 words8768
    count8768 rfl rfl (by decide +kernel)

private def words8832 : List ℕ := [
  0x2b600002b60cac13900000000b90000065427402f827402c40a70f6c00d1a7000c07f400007f405b1ae053a107c5390a9000f0488538081c7ad147c08109b42931324141075c00005e43ea14502ff150c50317ac5020c5c20b0c5c16d0c5820a0c5473505740000cec10a0d14000
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8896 : Nat.count occurs 8896 = 5469 :=
  @extend_checked_chunks 8832 8896 5414 55 5469 words8832
    count8832 rfl rfl (by decide +kernel)

private def words8896 : List ℕ := [
  0x22300a501dc30c01dc4e201d88b61fb07961a54a5a12906b80000425187042500008f7000051d00008fa24888f90344000068c00000003d1043c0000ccc28402f87500c346c60c306c603446c5034445322c42d11af02d1056045108d82aa03d00fb03d00fb06e402a247c78700002a2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count8960 : Nat.count occurs 8960 = 5524 :=
  @extend_checked_chunks 8896 8960 5469 55 5524 words8896
    count8896 rfl rfl (by decide +kernel)

private def words8960 : List ℕ := [
  0x3c004708431b640000cfc646000014d23680e50f584e301882dc0188000003c0000f501f518c84430818000081839c13e44230d1c0000d1c58e0d181da06140ab06141d90610a1f060c26b1cb026b0d58000245008c017485b00f00b100f00000374000115c282033407d033056a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9024 : Nat.count occurs 9024 = 5578 :=
  @extend_checked_chunks 8960 9024 5524 54 5578 words8960
    count8960 rfl rfl (by decide +kernel)

private def words9024 : List ℕ := [
  0x3b893f059c033168c0180000081000058e028c9d402881d00cd40001db40721db02b801a05d0148441d14801e605ec37c15cc0cf0554303000029700dc1b308285d108240880a34088000008717b808717b4432066c6ec10dc16c22ec0000c1c62d0d700391158039115803805c43c1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9088 : Nat.count occurs 9088 = 5636 :=
  @extend_checked_chunks 9024 9088 5578 58 5636 words9024
    count9024 rfl rfl (by decide +kernel)

private def words9088 : List ℕ := [
  0x2f128843e3157414c18fca1c0b403411b9c00006609dd06601eb02c81ea18a4a2a02e490f000026418bc263112426303980d403984e400001961d5412415d812317cc17514d8174063c1ef0f3899c06cc53706cc00000000e00aec81a0aec81a00008b51f547f903bca4703bc1f4
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9152 : Nat.count occurs 9152 = 5693 :=
  @extend_checked_chunks 9088 9152 5636 57 5693 words9088
    count9088 rfl rfl (by decide +kernel)

private def words9152 : List ℕ := [
  0x20980de26841d11eec61909d04bf09f41cb0ab802201cc02201cc04e060004d05fc00005fc6e70aac0000aa81161a18158000048409bc48425080ae147808b01745390b5064a09741661c780e600000e600c40e500c00e401bc0e401bc08601b83f50f083f4024033c01802e801802f1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9216 : Nat.count occurs 9216 = 5753 :=
  @extend_checked_chunks 9152 9216 5693 60 5753 words9152
    count9152 rfl rfl (by decide +kernel)

private def words9216 : List ℕ := [
  0x3602e2200c0002008257147003905980381e900001e9000017ac701080c04e0000525011050c22dc00006c447d00003190ef00000a8c0b304747770b8c8d60b8c3040b4c303122c2eb182800015382d5004854a1334549005000007a800007a44c620d039d20d061617b43ef24c03ef
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9280 : Nat.count occurs 9280 = 5807 :=
  @extend_checked_chunks 9216 9280 5753 54 5807 words9216
    count9216 rfl rfl (by decide +kernel)

private def words9280 : List ℕ := [
  0x73c5f60d105de0e0caad008c77417c8a070cd4164000016308d891d08d84760f8c337074c47505ac08b04d419604d456a04d056904d040a04cc23e04c856807f455b11c44cb00000da1210adb0b240ea27388be0c6c8be0c6c000203c0002a1800003f83c103685b803688e503649a1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9344 : Nat.count occurs 9344 = 5866 :=
  @extend_checked_chunks 9280 9344 5807 59 5866 words9280
    count9280 rfl rfl (by decide +kernel)

private def words9344 : List ℕ := [
  0x298125029812512c037e2330018000c1900b480c900000c905801af0580566057c24207983780fb82751cdc132007808d013c08d013832a1c3c3ce1b8c0290b0c0000b083860b083850b0438500001b12458000245801d00c86e027e86df147c474147c4f90c883d211ac3d2088c238
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9408 : Nat.count occurs 9408 = 5926 :=
  @extend_checked_chunks 9344 9408 5866 60 5926 words9344
    count9344 rfl rfl (by decide +kernel)

private def words9408 : List ℕ := [
  0x19830d019444913406912430690001c35802244b4262048001ec03b054c0c505480c505483a7054486f06b8000155806d15544e61f780001cbca4d0258a4d025811714403d5067811906c811906c871b151874a12ac7a20db87a202dc0ec14e44580a1c178276811118bc0cf0df4126
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9472 : Nat.count occurs 9472 = 5988 :=
  @extend_checked_chunks 9408 9472 5926 62 5988 words9408
    count9408 rfl rfl (by decide +kernel)

private def words9472 : List ℕ := [
  0xd40861d402641d4026407682630c8caef000007a00001e6021c50003c450003c44ff1f780421fb84fe1ce830903e832e03e818d03e418c03e418c03e018b03dc6c0013857901380411c88a4808b874c25a065d115417411501ac00541ff00548aa00505d0073c2c0019c160019c0ee
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9536 : Nat.count occurs 9536 = 6050 :=
  @extend_checked_chunks 9472 9536 5988 62 6050 words9472
    count9472 rfl rfl (by decide +kernel)

private def words9536 : List ℕ := [
  0xc508f804e0b3879c02ec845009c33a009c33a047c18114b46d6034419a059832a05982e705942e705902e60590a6d0c2ca6d0000a6c122c2800ac04991cc40000644aa4064006c258406b05a80da01e049401e014f097814f097814e067c62001487fa03c026c03c00ba00d426b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9600 : Nat.count occurs 9600 = 6111 :=
  @extend_checked_chunks 9536 9600 6050 61 6111 words9536
    count9536 rfl rfl (by decide +kernel)

private def words9600 : List ℕ := [
  0x16800001642000ff416c05c41d425f447d25f035021f406114c01ad017436901745c20170318219855b02b41c1080424b080424a00d032b000013807c008d01803ae018030b017c038017830428f43030da805a14140fb12d42cc07906800d5011815a0117159c4eb0e6c0002b600c5
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9664 : Nat.count occurs 9664 = 6172 :=
  @extend_checked_chunks 9600 9664 6111 61 6172 words9600
    count9600 rfl rfl (by decide +kernel)

private def words9664 : List ℕ := [
  0xb82b200b843f00b42910bdc2b7080056e213c145203807a1dd03761f882a31b200b91a0c1cb18b41cb18b41b919581b9078069a07804b6077c6fe227c1c4227c12002c008102c008002bc75502b821f15fc0000640311148c744022400008a41ea10bc27210bc43c016c674016c3c2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9728 : Nat.count occurs 9728 = 6234 :=
  @extend_checked_chunks 9664 9728 6172 62 6234 words9664
    count9664 rfl rfl (by decide +kernel)

private def words9728 : List ℕ := [
  0x9861f600a50d1c0000ba06ae0d182a103584d9182c0f11c2c0f1096c1b3047c14b22904af10c84ae09bcb770da8aa928a417700000001ab04c000008d106dc7320a2457c271831b098431b098427800a870c05780000ac89de067c000234031306d443a1fa018106b800006b43da
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9792 : Nat.count occurs 9792 = 6290 :=
  @extend_checked_chunks 9728 9792 6234 56 6290 words9728
    count9728 rfl rfl (by decide +kernel)

private def words9792 : List ℕ := [
  0x1fac29708fc51a0acc0d20384519038051800004b803a44b803a44b703a04b708384b608384b505ec0a211880a201245b801245b701205b7228c4f70f187340f742f00f7446f0f704260f6c3ed19c425a0c546de0c544e301846fb01846fb0bcc41711d48a311d400002f800002f42ab
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9856 : Nat.count occurs 9856 = 6351 :=
  @extend_checked_chunks 9792 9856 6290 61 6351 words9792
    count9792 rfl rfl (by decide +kernel)

private def words9856 : List ℕ := [
  0xb981460b981100a7c74807f4089114c08906a06b5041c8d914643ba1c581e016bc46e169c3d714f42f921742f90a4c0000368a4f05f42c60cb47a90c7029a079429a0c6c2b30fac45b0fa84f30fa86220fa46210ed42c80ed42c70ed017705180220ecc0220ec800e0a740201dc8020
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9920 : Nat.count occurs 9920 = 6414 :=
  @extend_checked_chunks 9856 9920 6351 63 6414 words9856
    count9856 rfl rfl (by decide +kernel)

private def words9920 : List ℕ := [
  0x7381a7073868507342cc148c2cc2a842cb1270000113042304a442313684221bd82bc1d105e514f05e402700061b5873513fc7f11a400c20b0428202f01ed2184281254418e1a8018d095c4f11e0c1c6000009900004ef01e4000047800000f4751144c177144883204b81470b9c147
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count9984 : Nat.count occurs 9984 = 6473 :=
  @extend_checked_chunks 9920 9984 6414 59 6473 words9920
    count9920 rfl rfl (by decide +kernel)

private def words9984 : List ℕ := [
  0x163815104a826b04e07be1d9080d16dc1200cf80dc0f0c18c0ac018c0abc78c015405c12e885e16c037a000082d1b705541b6c6021b6c24b1d343191d301360a941362c144fe03a46b013986af12049d502d039e02cc00002cc00003d001c000000006b09e21bb030a26a46d313981a7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10048 : Nat.count occurs 10048 = 6532 :=
  @extend_checked_chunks 9984 10048 6473 59 6532 words9984
    count9984 rfl rfl (by decide +kernel)

private def words10048 : List ℕ := [
  0x888a3a10600000c341b712c83ad00001050000167006c4bb0b340a80b340a80b300a72c1c07a11dc07a1ba00791dc00780f3807805f01bc060480411e007f16ac07e16ac803009080200902d7074417904fc1790e280d109304b720641a115844800d44401182013523fc000253411c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10112 : Nat.count occurs 10112 = 6592 :=
  @extend_checked_chunks 10048 10112 6532 60 6592 words10048
    count10048 rfl rfl (by decide +kernel)

private def words10112 : List ℕ := [
  0x2a7442e07502e507509cd045000010348d710349bf0a685a100001021dbc93308d81a104d81a1020c61b01145350ddc3860a88060032c1052be81040b08734238804212a0521000015e03040af0000a1e2bf8313084010107801d80e14000207454a16dca0722ec1420280158018c158
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10176 : Nat.count occurs 10176 = 6651 :=
  @extend_checked_chunks 10112 10176 6592 59 6651 words10112
    count10112 rfl rfl (by decide +kernel)

private def words10176 : List ℕ := [
  0x8e443602e422006307d115700c107a848811cc277071044d01940f225104641d400dd0b9402606c4203040c066145016e202c1d5041407903b4079041010b040c4d300644d311280001f1800000001d8037412f037012f0cd4092152424505bc2441060244146c42802b820b085011b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10240 : Nat.count occurs 10240 = 6712 :=
  @extend_checked_chunks 10176 10240 6651 61 6712 words10176
    count10176 rfl rfl (by decide +kernel)

private def words10240 : List ℕ := [
  0xa188101894000080c00010f40bc0d2c2e70d2c2e60d28000072c6b9072808e072808d095c08d0af008c221c50924d4000065c042065c49d06585bb06589c500006250e842230c600ed11000ed1f2801411b80eb06300fc062c3ec001c49615e445a0b3820800004fb2ca40412178041
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10304 : Nat.count occurs 10304 = 6770 :=
  @extend_checked_chunks 10240 10304 6712 58 6770 words10240
    count10240 rfl rfl (by decide +kernel)

private def words10304 : List ℕ := [
  0x105c0561b941dc0e3c1dc1a381db1a343a100001e01eac1ef1eac2a11ea844207d044101c000d05a800c073881204e02320fe423116b046b057046a0570469056c1f90fd01f80ab010c15d810c17b0c0423883cb2a140000d7078103fc39103385c8000088f00000000a1cb670a1c70a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10368 : Nat.count occurs 10368 = 6829 :=
  @extend_checked_chunks 10304 10368 6770 59 6829 words10304
    count10304 rfl rfl (by decide +kernel)

private def words10368 : List ℕ := [
  0xb1c67f10ac70f20143fb010860511882130818a600814a5f098000000004cf06400c304741b528e40f400c40f4128c295035c1230358b9f1194380085c38019d41da04bc1da00201d904440a011340a0113009f0fdc08a211409e0f6c0c3152c0c308641820860182057c05700fc057
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10432 : Nat.count occurs 10432 = 6891 :=
  @extend_checked_chunks 10368 10432 6829 62 6891 words10368
    count10368 rfl rfl (by decide +kernel)

private def words10432 : List ℕ := [
  0x3b00a1192c2470ad85c60ad8349009c34920fc5531024000277890f0dd090f277042015f490e00002c000f456c06d00bd016c152077495205384c5024c11c15d000008582c026800000a204a70fdc183011822c033822c03340c803300c803300c7032c1f90e44b2f09d028609d0570
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10496 : Nat.count occurs 10496 = 6951 :=
  @extend_checked_chunks 10432 10496 6891 60 6951 words10432
    count10432 rfl rfl (by decide +kernel)

private def words10496 : List ℕ := [
  0x8c83bc00283bb09481340538134087c1330ab42c80ab01561e480001bb07dd100c41c275808e048008e04801ca004022c1d500a812bc057102c39710283e119cc58201d058101cc58101cc89b01c889a1c7040605903752afc36f06980002e387b108689cc08680a32a840440b700a2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10560 : Nat.count occurs 10560 = 7013 :=
  @extend_checked_chunks 10496 10560 6951 62 7013 words10496
    count10496 rfl rfl (by decide +kernel)

private def words10560 : List ℕ := [
  0x5a500003f600005a42a409c805449c80540447054047305909c6058c037277003707f8036007c43100180190978019117835905b07d4091c4e2091c4e11cf03640df40e824f060c147c11408100de2a500de11700dd0fa408d07580dc09500db0730048000000900005fc08c827b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10624 : Nat.count occurs 10624 = 7072 :=
  @extend_checked_chunks 10560 10624 7013 59 7072 words10560
    count10560 rfl rfl (by decide +kernel)

private def words10624 : List ℕ := [
  0xa300b90a2c00000004ea202c25c24c460104d00000d6058b0eb00791a9046509380f3070808b11d80c0000023d094c036146403509b00782a801ea00540040054003005000312781061274a680a482b306e00fe05b80ee05b476907043a000443a0004039f2bb039f22c4645158c628
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10688 : Nat.count occurs 10688 = 7132 :=
  @extend_checked_chunks 10624 10688 7072 60 7132 words10624
    count10624 rfl rfl (by decide +kernel)

private def words10688 : List ℕ := [
  0xa340d90a340d90f440d830a80d800000d700000d60cb002301d85aa01d861601d411a0fc8035199813329080000f0428918d05d514c01790aa817814bc3770b7039319184d0006055f1cac12c2edc0002e4c40f196440f0a0021c03203cc036810e1e3c049052c19312d434a0a30006
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10752 : Nat.count occurs 10752 = 7192 :=
  @extend_checked_chunks 10688 10752 7132 60 7192 words10688
    count10688 rfl rfl (by decide +kernel)

private def words10752 : List ℕ := [
  0xafc09b001409a00101db056845722bc89e309826903a409405807f3095882400c81280c642870c6029509981c11ad422e1ad06f7264c1da209805c090808704d819404d838804d438707f85ce05d400006884e20f1404406383520c703520f0c3510b90066046406524540001028293
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10816 : Nat.count occurs 10816 = 7254 :=
  @extend_checked_chunks 10752 10816 7192 62 7254 words10752
    count10752 rfl rfl (by decide +kernel)

private def words10816 : List ℕ := [
  0xaf802c0af47211cdc1e7084c0fe084c0c52d441e21f8481a2c280a61d8c53919140b00a6c5380d483dd01901090000000025452c04781b404741b31b8c58701f858601241f601f449e0ca0154147c64b086864b147864a147445f04f414e066811b09f014d20d814c02841b50b001b4
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10880 : Nat.count occurs 10880 = 7316 :=
  @extend_checked_chunks 10816 10880 7254 62 7316 words10816
    count10816 rfl rfl (by decide +kernel)

private def words10880 : List ℕ := [
  0x32cbf00318a3513b464c14305ac00000f5003c4d5003c5f3003809a1bd84c602182651b2c1f606781f61d241da04141da1ed01d900f81d902ac1d802ac09102a80910a6c0900d3c01c06200462f6037f2f5c00023d026d030826d09cc4ce09cc9b2005c16b00588ac00588ac00548d8
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count10944 : Nat.count occurs 10944 = 7378 :=
  @extend_checked_chunks 10880 10944 7316 62 7378 words10880
    count10880 rfl rfl (by decide +kernel)

private def words10944 : List ℕ := [
  0x26c4000085c615021c6150040614308c55c01e82ce01e401108e401108e40100bc80100bc400f196000e0ea81bf01381bf007c1be01340ef01300ef041c0ee223c0ee00000ed0000211056002f055c2f31a64181295409a02f41b308b42ec08b404901cc46601c8945194c3910330ac5
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11008 : Nat.count occurs 11008 = 7439 :=
  @extend_checked_chunks 10944 11008 7378 61 7439 words10944
    count10944 rfl rfl (by decide +kernel)

private def words11008 : List ℕ := [
  0xa1447f000003726f06170240aee195c765121cc4100001521b809f401946b80d28bd70d2857400005741df0151195043519501e8037c7a403784d6141404914100c222440000a8c0110a8c0220a880210a840200a840200a802df0a7c2df0a7c4080a781ad000052f246c1b222e0139
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11072 : Nat.count occurs 11072 = 7498 :=
  @extend_checked_chunks 11008 11072 7439 59 7498 words11008
    count11008 rfl rfl (by decide +kernel)

private def words11072 : List ℕ := [
  0x39c06609980000030956002c07302f0000010c7de0e6c84315c0b341f10024057402316b80c80b640c80b600c71bac55401e4121195412106dc00008a03a80f8815521185be0bd8426205c0b702c40b700000b61f900b50c9c1440f94166155c99203e07dd10e012903906d9146814b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11136 : Nat.count occurs 11136 = 7558 :=
  @extend_checked_chunks 11072 11136 7498 60 7558 words11072
    count11072 rfl rfl (by decide +kernel)

private def words11136 : List ℕ := [
  0x29a0f7023700002982ccc5df1f345df05984060d4819f02100fc0000104015456107a40b507a00b407a048413d026402d82642a8406e20c406e05b836a0c302f100282f1002865b002465b03900de046c7e81790085158c6440d4423f0da45280da013701bc5322d4c43129c01b9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11200 : Nat.count occurs 11200 = 7619 :=
  @extend_checked_chunks 11136 11200 7558 61 7619 words11136
    count11136 rfl rfl (by decide +kernel)

private def words11200 : List ℕ := [
  0x19f029a12c414d04042e222f41d1001c2e7025c4461fc444506581b408cc71205cc36206f036206ec4c722000520dd00520dd071b095c000025058a024c58a024cc8a02481dd02486e81a100e5032018a06fc25506fc8f906f82321044232017c0b50b745cc26485cb2630118197829a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11264 : Nat.count occurs 11264 = 7682 :=
  @extend_checked_chunks 11200 11264 7619 63 7682 words11200
    count11200 rfl rfl (by decide +kernel)

private def words11264 : List ℕ := [
  0x1c883d7262c201124c29719dc29603d829505ec29900788c2000093b20ac04e20ac04e169caf90d344102a680001554ca61f0434f0f58013054001301100c60110773010cbea010c99201081d70104179010403a010003a010005d0444a47044018f0440192043c00006a80f206a452c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11328 : Nat.count occurs 11328 = 7743 :=
  @extend_checked_chunks 11264 11328 7682 61 7743 words11264
    count11264 rfl rfl (by decide +kernel)

private def words11328 : List ℕ := [
  0xc944e5109ca42020c45104b4a1a0f507cd11909a41288848041c9a3283047903842890b9828905e0d1c15d40e513600e5065824700607d92d284f52d5098703c401d03c001c0d7c5a40704abf0e341560cd41551c444880c2453030ec07b0000605000001e31949d202342ae1b0c3d7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11392 : Nat.count occurs 11392 = 7805 :=
  @extend_checked_chunks 11328 11392 7743 62 7805 words11328
    count11328 rfl rfl (by decide +kernel)

private def words11392 : List ℕ := [
  0xd9c7790cd857726d81990700427070021f06fc61d0eec0c70ee861c015c1c7144c621032006a0320069031c2031b38112028425315e408a12f430b048c64603c421103c4569003c039128015a0fccc110920041091c1cc091c15509180fc0918312168cb7d1238102123473619f00a2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11456 : Nat.count occurs 11456 = 7869 :=
  @extend_checked_chunks 11392 11456 7805 64 7869 words11392
    count11392 rfl rfl (by decide +kernel)

private def words11456 : List ℕ := [
  0x4c839205b839109fc66109f866003600ce03f0b80151420200001ee10b82690e6c18d0e682cf1adc018033008b05048bc08240bb08241c3068808006885e100300820ff82891218979264c67f1460016224c51411d4134073039b05f80c304c039a2a98111097039900f826c0da0262
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11520 : Nat.count occurs 11520 = 7932 :=
  @extend_checked_chunks 11456 11520 7869 63 7932 words11456
    count11456 rfl rfl (by decide +kernel)

private def words11520 : List ℕ := [
  0x1bc48391bc01041bbc2eb2090b381cec17930e017912e81780ea4244065c1a20b8c5120b8c0bb12100b028e4c760ac82470ac841306b025106ac9a106146df197410f132010f131c10e143010e059c004000010c155c19b228419a13801ba031814d082014405c06fc04cc04c04cc393
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11584 : Nat.count occurs 11584 = 7995 :=
  @extend_checked_chunks 11520 11584 7932 63 7995 words11520
    count11520 rfl rfl (by decide +kernel)

private def words11584 : List ℕ := [
  0x1c6019d00a019d02f442402f4abb02f09c002ec0720c4c06b0c4c0710e7c07106d40700e9806f0be82521de025100342511ddc1030054103028c2fe27d003d2e1c03d246c03c032c03b024c1a213f805a0d04a2d09f43cf18209c900e82d000e8b8e164c467164c08708203a81bc4aa9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11648 : Nat.count occurs 11648 = 8059 :=
  @extend_checked_chunks 11584 11648 7995 64 8059 words11584
    count11584 rfl rfl (by decide +kernel)

private def words11648 : List ℕ := [
  0x12c80001864c7b05189c71c9c28f13ec28e012c5e81ea81940daccf61c089711c041db1bdc6b601ec60301e836703002d901bc36604f461d04f420d0c744a904ac4510c7017b0e6c1dd0e6c000007000001e005601dc6ab0bfc6a50bfc2620bf82620bf42610bf40000a3426a09fc547
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11712 : Nat.count occurs 11712 = 8119 :=
  @extend_checked_chunks 11648 11712 8059 60 8119 words11648
    count11648 rfl rfl (by decide +kernel)

private def words11712 : List ℕ := [
  0x11280eb11281320ea800001885c801882cf018497915a49851fb420d048820d1fb023b1674ace19dc6b200001590a74b040400b0409e01e50e0c5ff0da05ff0fa8d1a0fa427a0fa44781a3c0000744a9907442e10080b220080b21007c15a0c1815a33341592fbc000016031e016074e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11776 : Nat.count occurs 11776 = 8179 :=
  @extend_checked_chunks 11712 11776 8119 60 8179 words11712
    count11712 rfl rfl (by decide +kernel)

private def words11776 : List ℕ := [
  0x2ec6790b28331271411d00005da02d800002948de159473233b861d36580d803e85ca069402203500210690298024821101a8d2001a4079128c68d12882e9244c9782fec2c3135838d1354bdb038473d349839006b44600194239019423c067c0080b7013521c409e21c00ec317c0ec
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11840 : Nat.count occurs 11840 = 8241 :=
  @extend_checked_chunks 11776 11840 8179 62 8241 words11776
    count11776 rfl rfl (by decide +kernel)

private def words11840 : List ℕ := [
  0x4d0a7404c000c22b27c855e00b484000b0427037042703705ce0a7c3ef05043ef1a3817a11dc03f204c03f31e0cef00bc77c00b877c148868f04341d011800bc1ae8108031c1ff2e941fe1b407bb0f4810b00408b70040385177c0280a840ff0358a37035876e035476e035076d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11904 : Nat.count occurs 11904 = 8304 :=
  @extend_checked_chunks 11840 11904 8241 63 8304 words11840
    count11840 rfl rfl (by decide +kernel)

private def words11904 : List ℕ := [
  0xa001450630d14088c10f12a810f13843d604f4ba7061c00f05080be1e840bd14e42e51f644eb0a9c0d70a9c4ea0a986320a987ab000028b04e433e01241e3073ca750e341350a4c135029800002984ea02943021a94015054c048091004705a4408085807009d403509d400709d004d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count11968 : Nat.count occurs 11968 = 8366 :=
  @extend_checked_chunks 11904 11968 8304 62 8366 words11904
    count11904 rfl rfl (by decide +kernel)

private def words11968 : List ℕ := [
  0x267021619d00240218023016c32d016828c19c828b116400001ec6cd01ec7e40be0240115c4e208c81a0115812511540b120980b106d00b0037430603706790370000036c2d706982d708442d611f408f05ec08e07b01ae012c7ea18c448a02b448a1adcaa81ad82a8102c07903f82fe
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12032 : Nat.count occurs 12032 = 8428 :=
  @extend_checked_chunks 11968 12032 8366 62 8428 words11968
    count11968 rfl rfl (by decide +kernel)

private def words12032 : List ℕ := [
  0x8c41a5090831609083150904018062826216e84ab07204b80720124071c12d02e002f02dc0a307ec64010c00db03540ed040825104082ab0ee42990f182990d0c18c07cc10409880280cec02805e04c819cc39f02044d10a783020be430214743011cbc3001cbc4d619143de19148ad
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12096 : Nat.count occurs 12096 = 8492 :=
  @extend_checked_chunks 12032 12096 8428 64 8492 words12032
    count12032 rfl rfl (by decide +kernel)

private def words12096 : List ℕ := [
  0x4005e900006e9018828400d019600cc28304ec2ea001c2ea0a341f711181f71de41f606f81ef09f81f509f433300c43cd0c084f90c088ce0c04ba700100b1080c44921e45e300005e200001e200d41e2191803e2c7413d10681e0005804c135404c135402010e8020062c1a610e41a6
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12160 : Nat.count occurs 12160 = 8553 :=
  @extend_checked_chunks 12096 12160 8492 61 8553 words12096
    count12096 rfl rfl (by decide +kernel)

private def words12160 : List ℕ := [
  0x7e011509d8405135896a0bf49750000974182c8ef182827906882781824b911718690010006408a01ca08a00a8089c79818e07a303747fb27901c00a984280b3c32a0fec000136c6a52400105240010523fc10403c0104187410316741f8003835d19207611cac6d11a6c6d1131c107
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12224 : Nat.count occurs 12224 = 8615 :=
  @extend_checked_chunks 12160 12224 8553 62 8615 words12160
    count12160 rfl rfl (by decide +kernel)

private def words12224 : List ℕ := [
  0x23ec0f3163c0f200842a702943bf0c9c6b0125c34b0bfc07c003066d1edc1930518193128c67508f0dc6296c6dd015ca500b348470d0c3cb0e283cb083406c064c06c059815f1b0015e2ac471e0a4871d2ac03d809181020918101091410111c410002bc1000b5c5cb011079309dc02c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12288 : Nat.count occurs 12288 = 8679 :=
  @extend_checked_chunks 12224 12288 8615 64 8679 words12224
    count12224 rfl rfl (by decide +kernel)

private def words12288 : List ℕ := [
  0x2740a30bb84890c4020c0c3c20c0c381e30c381e30b4c7dd0cb823f161823f064423e01c802a180c0ab04bc0aa065448c0d50252228801520681c420681c318381c300001c2169024c0000e4e0b040410e6c2e90e6c1af04541af04cc52e04c82df04c857505e857425f80f40c340d6
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12352 : Nat.count occurs 12352 = 8741 :=
  @extend_checked_chunks 12288 12352 8679 62 8741 words12288
    count12288 rfl rfl (by decide +kernel)

private def words12352 : List ℕ := [
  0x4c068004c34204fc34104fc34004f8bca04f46e205985ef059844a05947a10578000107012d031418d0fb817403b817303b87b91f9c7b817e407f087c05f087820e187c1660c70165014c165014c18300f040c11c400011c4138067467f06743e607341be11b80a500000a502140a4
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12416 : Nat.count occurs 12416 = 8802 :=
  @extend_checked_chunks 12352 12416 8741 61 8802 words12352
    count12352 rfl rfl (by decide +kernel)

private def words12416 : List ℕ := [
  0xc5033c2f6813c30f42f40be03b0091c071091807116902fd004c023083c308083803f06a003f10c41b80f804ea04e4719321804618f43ad060c3fe05883fd008420c1a8415300001530e8815221ec73b00d873b00d449102444910244490024048f023c217055003d054c03d0ccc03c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12480 : Nat.count occurs 12480 = 8865 :=
  @extend_checked_chunks 12416 12480 8802 63 8865 words12416
    count12416 rfl rfl (by decide +kernel)

private def words12480 : List ℕ := [
  0x5502a004443230d10258037c3b7039413b0ea078a0be85910be4ca521e43281074ea0021c0001cc897c09300b50d700b408bc0b40c6c5a80e645a70e605a7163430a15e430a0380309038030802fc308051c0c82ed81870cbc00030a45c030a42d800bc2d704742d7018c1b00e6014e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12544 : Nat.count occurs 12544 = 8927 :=
  @extend_checked_chunks 12480 12544 8865 62 8927 words12480
    count12480 rfl rfl (by decide +kernel)

private def words12544 : List ℕ := [
  0x21280002388293394c2930c0004c07400772990139018426b00ec26a03187b201347b20130260058c1bf0588aaf00fc6f100f881f00f881f00681e200644fb20907f410587f410547f30f003260f0032508240f403005d803001f402a01f404c81f304c409e019c09e1f2009d055001f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12608 : Nat.count occurs 12608 = 8990 :=
  @extend_checked_chunks 12544 12608 8927 63 8990 words12544
    count12544 rfl rfl (by decide +kernel)

private def words12608 : List ℕ := [
  0xf4a8e0bdc0941960eb704843ed09c83ed15e017a0ea83eb095031828200a10acc3e00d741f003f469c29b84422f5c1e82f5c45a079010d0470021046c0d001f01db123c44f04a84ee11fc0d5047c2160dfc147123038a08f41f219d41f1249056f079807600281160f5802f212c375
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12672 : Nat.count occurs 12672 = 9054 :=
  @extend_checked_chunks 12608 12672 8990 64 9054 words12608
    count12608 rfl rfl (by decide +kernel)

private def words12672 : List ℕ := [
  0x1c427a01ac2011d0c201090414a09049d109002c9090004008fc02004d402004d401f091401e00cc01e00cc01d00c801d33f400b05a001b000001b0c2401a1af85c90560b8c1af44d400f424825483430b508f201748f129948f106907ab0834aad150064a1770b4600002a912846b4
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12736 : Nat.count occurs 12736 = 9116 :=
  @extend_checked_chunks 12672 12736 9054 62 9116 words12672
    count12672 rfl rfl (by decide +kernel)

private def words12736 : List ℕ := [
  0x2adc137068c1ae15a01ad16b01ad05c41ac0f5011e0aac0bb1a101aa087837d087837c05b086605b01442c681432074284012002307e802306780222a500210414000041470304104e1040c0761c184e01c1802413c014f016808513bc3d4020402800f4027047802704740260134783
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12800 : Nat.count occurs 12800 = 9179 :=
  @extend_checked_chunks 12736 12800 9116 63 9179 words12736
    count12736 rfl rfl (by decide +kernel)

private def words12800 : List ℕ := [
  0xd811400d8cad00d453500d03bd18bc35e04e435e0bbc4fb1de818229f4182154407c063007c062c07b070407a0f3043a1bb40af28a072c28a03a00a4c4b50a4c2260a4814f39506a111e0669176817e181407401282a80c1c2a711004690d9441d0c083f9028841c02883421d3c305
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12864 : Nat.count occurs 12864 = 9243 :=
  @extend_checked_chunks 12800 12864 9179 64 9243 words12800
    count12800 rfl rfl (by decide +kernel)

private def words12864 : List ℕ := [
  0x1a846e407f41a9149447c05ac02a05ac02a09b00290d5004b0d4c04b252404a134475b0eec6700b9812a009012907343bc07342b905480370634610063061011d45b211d46e4079863c0a6063c09e43140ae418609f418609f40c110640c121041b303582af03584b303c4a81070025e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12928 : Nat.count occurs 12928 = 9307 :=
  @extend_checked_chunks 12864 12928 9243 64 9307 words12864
    count12864 rfl rfl (by decide +kernel)

private def words12928 : List ℕ := [
  0x45406f077c0001424350090cc6f1050902104c90205f40fb044c0fb06680fa04a82790664279066001d24301da1d540eb068885606888560684c8c06800b506800b51ce00b41cdc0b40e58e380e5814010308ed103009a00e0103164410216444b816400e8093c01517e42c00570438
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count12992 : Nat.count occurs 12992 = 9370 :=
  @extend_checked_chunks 12928 12992 9307 63 9370 words12928
    count12928 rfl rfl (by decide +kernel)

private def words12992 : List ℕ := [
  0x1ec44bd0c4c23d0c4c23d0c482cd0c482cd13402cc0bf425f1a2c10a20b02f8319c2f800003e704c83c608ac349009c34921201ed012c2fe012c4330128050012800a012400a0120abb0120236011c0a0080809f2500e7b03a043f070853f046021904602c0045c4e7045c54f0458405
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13056 : Nat.count occurs 13056 = 9433 :=
  @extend_checked_chunks 12992 13056 9370 63 9433 words12992
    count12992 rfl rfl (by decide +kernel)

private def words13056 : List ℕ := [
  0x142023c03941df000003222582132ce82120d0421204f47b802501bb2a282681470106065c33600f44d626681ec09dc1eb15600990030099003034c1dc8a5e2e907c308c49d216dc607313c1cc0bc80860bc42792d102790a682780a640a100000e02b103a4241c3f729e03f62cbc237
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13120 : Nat.count occurs 13120 = 9495 :=
  @extend_checked_chunks 13056 13120 9433 62 9495 words13056
    count13056 rfl rfl (by decide +kernel)

private def words13120 : List ℕ := [
  0x16d862f103c2a910382a82fb00610d640611ccc0b202884b623e4198001c1d90c501d80c50c161c583a512c8ebe1ad4000019821a019438306a8003069000307e422c24e888f027c20c0e7444528ac44426b8443272444300002e901e025706c01e706c0504072426209cc7780b70239
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13184 : Nat.count occurs 13184 = 9557 :=
  @extend_checked_chunks 13120 13184 9495 62 9557 words13120
    count13120 rfl rfl (by decide +kernel)

private def words13184 : List ℕ := [
  0x22480f600542e200549270b487950b483440b445df315076803ac3ca03ac20500702040b7c26406641cb054099e2cd41b4103c2d204b46a50dbc9f90d2852d1e848370bc41b30bc0b3d0f7468c0a8024e0a8024d0cb04cc0cb0a6a08280002a4c6ee1b9c0000ce8514092c2b816dc2c0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13248 : Nat.count occurs 13248 = 9619 :=
  @extend_checked_chunks 13184 13248 9557 62 9619 words13184
    count13184 rfl rfl (by decide +kernel)

private def words13248 : List ℕ := [
  0x386c111269014f04b8027000014e244055f0818432000071117e4710013c1ef01381ef169005c009c05c009c03121d005a063405a0ef03510eec12a038c2610388c2503884d7026848a026402901a0356020835530e04d01a8809c13f009c13f026813ec26713e8266021c68502184a7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13312 : Nat.count occurs 13312 = 9681 :=
  @extend_checked_chunks 13248 13312 9619 62 9681 words13248
    count13248 rfl rfl (by decide +kernel)

private def words13312 : List ℕ := [
  0x278c6b30a0c2f10b24b4f0e708de265c0f604200480640b49040431c0044cf1004022a030c40514842bb39082ba08f046d026434702640fc0260dfb00405960ff011b0ff05950fec1ff079c072249c1eb02881ea0e780050c840050e740040e708620274032027407002700700e68571
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13376 : Nat.count occurs 13376 = 9745 :=
  @extend_checked_chunks 13312 13376 9681 64 9745 words13312
    count13312 rfl rfl (by decide +kernel)

private def words13376 : List ℕ := [
  0x1c78744084822308482230ad83a50ad8c7100f8a2d0b3400011547dc031cb9f125cd4b0dd068f2e9468f1b8468e1b8419e1b803063e180000d2c5b614085940ef42690c580f813985a81b383981d881f501c41f41dfc291108c29104fc74308c00dd0ba427413bc27413bc27319002cd
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13440 : Nat.count occurs 13440 = 9807 :=
  @extend_checked_chunks 13376 13440 9745 62 9807 words13376
    count13376 rfl rfl (by decide +kernel)

private def words13440 : List ℕ := [
  0xf048730f008b127003b425bc3b41a141281a141281a10005077411b1a7011b1a7028c041c3281a6c4c01fecf9a23840eb0de06b313ac4921a0428d01908ec2aec4de30cc05a14b805a000005911c019c0dc019c1f1019b07b043610a014801f4148109c14700b814600b82dd00b403f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13504 : Nat.count occurs 13504 = 9870 :=
  @extend_checked_chunks 13440 13504 9807 63 9870 words13440
    count13440 rfl rfl (by decide +kernel)

private def words13504 : List ℕ := [
  0x8585e80858d3a0854326023013e085000e300c44010a04400ec80800368a1c036481203641622e9016106d81611d0c16009184dd17944dc03e03a2030419e06040d51c5c8810320881090c5cb03588f1176404b1ae40dd003007e025c40f025c0ee02580ed025863102546b70f04b18
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13568 : Nat.count occurs 13568 = 9934 :=
  @extend_checked_chunks 13504 13568 9870 64 9934 words13504
    count13504 rfl rfl (by decide +kernel)

private def words13568 : List ℕ := [
  0x1c284f4012879e1484096069806f06980950760094147c094147809314f809205e409226cc35405c00a0161857216dcb36112417a094017a35a826d30bc26d384c26c1ec470e07385a80ee86151d846140b700000b704650b6c0040a0c77606ac2ce036441c06a841c06a441b15780ed
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13632 : Nat.count occurs 13632 = 9997 :=
  @extend_checked_chunks 13568 13632 9934 63 9997 words13568
    count13568 rfl rfl (by decide +kernel)

private def words13632 : List ℕ := [
  0x8ec2ab14082ab14082c00990bde00945ce1c547212e907be21888b315c453701d46c500ac1e90e841e82b840a1285c01219ec4ec0c580bc0c580bc378415600001551924155025029e0510632050c54704a0552050847205087e905041e71468b7100007be01c08f701bc8e62c90528
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13696 : Nat.count occurs 13696 = 10059 :=
  @extend_checked_chunks 13632 13696 9997 62 10059 words13632
    count13632 rfl rfl (by decide +kernel)

private def words13696 : List ℕ := [
  0x31c24f031824e1fdc08c04c878f057c5ba05785ba05745b9245c186156c20d00304cb072c06609542c01758413175818a18f057218ec1fa13f0730056807504f80740c4816102a4c8f02a41f403140000c800a10c7c0a001c00a001bc12109d8aed02042b5155428429240bb08f021f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13760 : Nat.count occurs 13760 = 10122 :=
  @extend_checked_chunks 13696 13760 10059 63 10122 words13696
    count13696 rfl rfl (by decide +kernel)

private def words13760 : List ℕ := [
  0x17b81d013e400015a400026845370b6c12216649490288260028812a0f5c25f018891401880380184363018036313283620dbc36200385770238207013c0e71ce00e71f444c52b208010e140b9148c3b20c1c3810db06fc03d86490ea433d0b6000b07d001807cc01703200160320250
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13824 : Nat.count occurs 13824 = 10184 :=
  @extend_checked_chunks 13760 13824 10122 62 10184 words13760
    count13760 rfl rfl (by decide +kernel)

private def words13824 : List ℕ := [
  0x1edc642111c00401a083019b039805c88653520f6722e02a623fc29c155031b08480700848733007c73308402830d3c48b0d3805402d428702d01d702d026202cc73e0460000045c00009b447d168847d0c542990c548b60074ad7320839f08282de0cbc39e0a983ca0a982b90a942b9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13888 : Nat.count occurs 13888 = 10246 :=
  @extend_checked_chunks 13824 13888 10184 62 10246 words13824
    count13824 rfl rfl (by decide +kernel)

private def words13888 : List ℕ := [
  0x7e4aa52b1464f0aa0ba814382e0019032708c08e808bc00008b85d6033c6bd033c07a0338000033800003340b6033043706bc16f06bc60105ac55406b872700cc96500cc6b02b0c39b104c46f0d280700a4081b26c831a115080614ac5dc11845dc0b505db0ffc51f0414842041053b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count13952 : Nat.count occurs 13952 = 10307 :=
  @extend_checked_chunks 13888 13952 10246 61 10307 words13888
    count13888 rfl rfl (by decide +kernel)

private def words13952 : List ℕ := [
  0x2285660a7c0270a7895208709510870c1b1b106311b0c1470e800db0e8000018700cd0dc8c4911ac28100b0610181c76516645e312e45e314a42590f1838b10d406910a81e50f504490c380540fb844803b43f605b842605b842605c845802982c81fac00b0c6400b02801a007e8226
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14016 : Nat.count occurs 14016 = 10370 :=
  @extend_checked_chunks 13952 14016 10307 63 10370 words13952
    count13952 rfl rfl (by decide +kernel)

private def words14016 : List ℕ := [
  0x109441f0a801082124108244c0ed332040106606490bfc648034c78803486b8096457a09643be09605630cc077b0cbc72009a449009a40550000c2d00005d40b3c16f00b84db00b43a7041c0a2041c0a103280a108ac0a02ba809f37a03e41c446b217f861800dc48d01f45eb04bc5ea
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14080 : Nat.count occurs 14080 = 10432 :=
  @extend_checked_chunks 14016 14080 10370 62 10432 words14016
    count14016 rfl rfl (by decide +kernel)

private def words14080 : List ℕ := [
  0x16404be041047300645c916ec0a006580a0039809f23dc1700e046d80e04549024446908684af2328ed6349010d1a7414c13c81f712042650b34492018021e1b9c0ac0d7039e00d4363122439d12245b9127090f02ec2cc096864901ac08707c83b3097c1361c0c051108ceff084c10d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14144 : Nat.count occurs 14144 = 10496 :=
  @extend_checked_chunks 14080 14144 10432 64 10496 words14080
    count14080 rfl rfl (by decide +kernel)

private def words14144 : List ℕ := [
  0x3901af038c49216f08d2002814c002420e0dec04800000471c840471d183b21fa40210f18318004c09b004829017f83162bccc4626589572f3c382009861101806100180111017c1102f1c38c2f1812d32643f60068c84043026a08f851808f82c508f405c08f09fc08f0a610610a60
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14208 : Nat.count occurs 14208 = 10559 :=
  @extend_checked_chunks 14144 14208 10496 63 10559 words14144
    count14144 rfl rfl (by decide +kernel)

private def words14208 : List ℕ := [
  0x1acc0da295405e0e084c223c01b2073c62b073c3bc07384e51efc1ad10783eb05203ea10743ea1070b3d2be035e046c0e2046c1700468d4c0fa40d029f436c2268ce61584034158422d02240d50220ce311a4d4c11a0d4b1280a86127cb9014605542e2055404340a439c81b013f41b0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14272 : Nat.count occurs 14272 = 10623 :=
  @extend_checked_chunks 14208 14272 10559 64 10623 words14208
    count14208 rfl rfl (by decide +kernel)

private def words14272 : List ℕ := [
  0x902a2008c0bc007086500702c0151c9f1151c75b151801f01e401f05c834f34e464c04345dc0bdc5db045472200380ea0df087414c838c16b4cd014240a50ca819c14200d30f285e715a0b3e004c89b067c3e90d3800f0d341b60d347310db40091e541d115e8511374c1cc10240da
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14336 : Nat.count occurs 14336 = 10687 :=
  @extend_checked_chunks 14272 14336 10623 64 10687 words14272
    count14272 rfl rfl (by decide +kernel)

private def words14336 : List ℕ := [
  0xc0af16dc40a16843430f04343114c0701c8c4b81fd440d1fc48651a38446125463c125463b05743cc090063a10d000004e8f5604e8d9804e423c00a437636d437634e02be0718111071824712c0952161c0ad08340ad01f83ca07680f307680b207641b51c84b2c00d834b00d8cbe
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14400 : Nat.count occurs 14400 = 10750 :=
  @extend_checked_chunks 14336 14400 10687 63 10750 words14336
    count14336 rfl rfl (by decide +kernel)

private def words14400 : List ℕ := [
  0x54c0cb054c0cb38c858b068c970071033c16404840c5c621047c0930478cd30b1c127055c41f1e2c5921e2805f00f40f5033cddc1174ddb13d42a80a48ca019d89dc07c4b270c7813400e0e2f00e051f04744af1a0409d077c495077c0ea03d06a007681a50cb41a50cb41c616e00af
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14464 : Nat.count occurs 14464 = 10814 :=
  @extend_checked_chunks 14400 14464 10750 64 10814 words14400
    count14400 rfl rfl (by decide +kernel)

private def words14464 : List ℕ := [
  0x708c9e098843b098443a16604e1188506504045601dcc42303e454503e428e03e005900582c0133018e11b043b13903fd0b903fc0c903fc109806d07080b6070859c07040c300002d204d82d204d82d108b00df03b47ec1514599092c2130928213073821209245680550bde0550261
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14528 : Nat.count occurs 14528 = 10877 :=
  @extend_checked_chunks 14464 14528 10814 63 10877 words14464
    count14464 rfl rfl (by decide +kernel)

private def words14528 : List ℕ := [
  0x16855b0f341f80f944710f90273068427310942e010902df09b068c303c83c1b2007f084c2cf11c006814ac60409d060409d03cd09cc1850db854d0db822d0db40ef07883600d985210d946151e944c403e41bc00ac63e00a83b400a83b40c580fd07940fd1ccc0fc08a01fb07081fa
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14592 : Nat.count occurs 14592 = 10941 :=
  @extend_checked_chunks 14528 14592 10877 64 10941 words14528
    count14528 rfl rfl (by decide +kernel)

private def words14592 : List ℕ := [
  0x17439d18e07ac05c86a72b880112cac0100f5c77518c0a0e00f02ac1e8c7661e8866b0b3c4510b384511444335015033401507ec07c811507c82ca07c40bf17d09ba172889207800e90fbc48101d86000fb843b059426705909771d704741d70344000043c2adc43b21fc1550ec00ef
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14656 : Nat.count occurs 14656 = 11004 :=
  @extend_checked_chunks 14592 14656 10941 63 11004 words14592
    count14592 rfl rfl (by decide +kernel)

private def words14656 : List ℕ := [
  0x210466c1cd400016ac56616ac0ff0fbc59d0fbc3ba18d034d1df82362d7824a035421c03542ac03502ac098443700c832f17781162560115369c06c0aac9f920f09190ed042f1a4824908c062800708c1044852004481260444125214045b064c45a0648459064808f0b3808f017408e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14720 : Nat.count occurs 14720 = 11067 :=
  @extend_checked_chunks 14656 14720 11004 63 11067 words14656
    count14656 rfl rfl (by decide +kernel)

private def words14720 : List ℕ := [
  0xc2017a000059d16c408201b85ac0b7837a0b786bb0b746ba26e84ca125408216283371c100fb0a080fa145404f21e00f90278be9083815b083415a06e40a71ad85dd0a3c7bb0a3c2980a106400a10689097c68907e043509cc43403843f60e089ef0e086f7030802c03082270304822
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14784 : Nat.count occurs 14784 = 11130 :=
  @extend_checked_chunks 14720 14784 11067 63 11130 words14720
    count14720 rfl rfl (by decide +kernel)

private def words14784 : List ℕ := [
  0x2b817002b81f902b48e2222c20e0850000084cf982eb40392eb0039272403800880371a488fc04380612034551265c551197c48e061029a32200ea02c47080f9024406d4250089030f088cc06088ca9308881002c481ce04185c4081402a0b2429a0b2029a265029900402340c241fb
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14848 : Nat.count occurs 14848 = 11193 :=
  @extend_checked_chunks 14784 14848 11130 63 11193 words14784
    count14784 rfl rfl (by decide +kernel)

private def words14848 : List ℕ := [
  0x101c91b2a689700ebc15c1a447f30ec40c907e463724c017802ec64d0b4064c078ca6e03505e8034c0b71b0402a17205f609f43e902380c3131c0c200d001e00cc1211cc00a925640a92f98fd02ce4cf40b5c1170b5c117112813d07ec09e127813c1290a9f24ec30b0f5424b32b41fa
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14912 : Nat.count occurs 14912 = 11257 :=
  @extend_checked_chunks 14848 14912 11193 64 11257 words14848
    count14848 rfl rfl (by decide +kernel)

private def words14912 : List ℕ := [
  0x5c0361019c206019c80f000036a0e3424113703890f7435a08bc388096827a09682c218942c218942cd189029715d435e065835d0e54515038c515038c01e038801d045c079045c46804584ed04541a905983fb067c02c28c402c171002b013009b012c09b012c09a2390972131c972
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count14976 : Nat.count occurs 14976 = 11320 :=
  @extend_checked_chunks 14912 14976 11257 63 11320 words14912
    count14912 rfl rfl (by decide +kernel)

private def words14976 : List ℕ := [
  0xabcf3e17703370284229270c8830d6c3730d6861b06581ad0d64fae01b07e301ac5ce0dfc23506947a0317c1c231786f518783b7187807b17c40ba047809f1558c9c0c1c3920c1c10607384af0c189a809449a8250c3c71dc003705e443a02f412d04c812d04c84381a0caf21a0c353
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15040 : Nat.count occurs 15040 = 11384 :=
  @extend_checked_chunks 14976 15040 11320 64 11384 words14976
    count14976 rfl rfl (by decide +kernel)

private def words15040 : List ℕ := [
  0x9f09d912387a212387a208f8c131c900941260b29090c43507306ef113026107104fa1320aef0b3c06316e006316dc0620b482fa3b1c2fa00388ce088800036bc8470e7822c1bc06bc08385222c400f8177c44c0f3c24823682c82ae82c8137c05f137805f123c05e10048c40fd4959
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15104 : Nat.count occurs 15104 = 11447 :=
  @extend_checked_chunks 15040 15104 11384 63 11447 words15040
    count15040 rfl rfl (by decide +kernel)

private def words15104 : List ℕ := [
  0x742130fd021304c4029063c31c19cc31b101846b33a87720d805ae05887980e044cf0e004cf09a412304b412304b48500820107047084e0ea075203400460b385280b345280b34176150852712700e7020436300503470050163004c4c9004c2fd00482fd190c86c1f54701068c9d9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15168 : Nat.count occurs 15168 = 11511 :=
  @extend_checked_chunks 15104 15168 11447 64 11511 words15104
    count15104 rfl rfl (by decide +kernel)

private def words15168 : List ℕ := [
  0x5b84390a4010c0cb410c305810b1b440710b840710b848250b805f30b7ccfe04b054a02cc23f0ef4b830a3022803d803403d80340d000330eb00332be4032194803118e0b3c010c199226c146226c1462268145185004a13d0000133c40f110c40f2a6418f068818f092418e2f3831e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15232 : Nat.count occurs 15232 = 11574 :=
  @extend_checked_chunks 15168 15232 11511 63 11574 words15168
    count15168 rfl rfl (by decide +kernel)

private def words15232 : List ℕ := [
  0x1b30272015806200000610fdc4a1017401e01746881c841ac30501ac2cb803c1064c82005c127113c1e603241e507a910c000015118d0d51062859d062459c01d045701d01d301cc1d302600b216980b20ed01801358180135899213542600e6c26042b4f9430540b120580b0146443a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15296 : Nat.count occurs 15296 = 11636 :=
  @extend_checked_chunks 15232 15296 11574 62 11636 words15232
    count15232 rfl rfl (by decide +kernel)

private def words15296 : List ℕ := [
  0x9042f5090418b06a86ec02e85322d745320bfc0710bfc0701ebc3f504b803504b850902e450802e06b202e060c099060614986051b38bf0032854f0b041200b2411f1a88560064003111788e71be488a1be017714d42eb0dd03bd0dcc3361ffc107022815e0298a9402986353cd8097
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15360 : Nat.count occurs 15360 = 11700 :=
  @extend_checked_chunks 15296 15360 11636 64 11700 words15296
    count15296 rfl rfl (by decide +kernel)

private def words15360 : List ℕ := [
  0x1f0851401804ca017c4c9004c32c0f1c0db03e838403e827a220449704c8ff404c805c0bac214138891c112891c00000ec1264d7601542d212b05bf12ac744041c41e0390f72038c3320e08c93091812f110c25310cc31f16b445310281ef08402da134d0d5134c19604a803104a8030
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15424 : Nat.count occurs 15424 = 11763 :=
  @extend_checked_chunks 15360 15424 11700 63 11763 words15360
    count15360 rfl rfl (by decide +kernel)

private def words15424 : List ℕ := [
  0x29ec51e3ca8cb009fc2620d703280d7016e0d6c7cc06cc38106c81e2184c5a52c401190d28118061830b20e08a0447c0c600000c508f0026086410608ec10600641050ae810507c045c1b9845c0ef42b514340f711780f6117459c00cca9f3aa488b194088b12f43ba12f41c712f03b9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15488 : Nat.count occurs 15488 = 11826 :=
  @extend_checked_chunks 15424 15488 11763 63 11826 words15424
    count15424 rfl rfl (by decide +kernel)

private def words15488 : List ℕ := [
  0x1af43611af436113c836031b4360023c1471408932221c0ba19ac33b0e6462b0e606f015cc10b00bc10b0b6c45407dc45311ac0dc01fc091123c61e10301e310301e3102c50937940e21d741390d8c12501b43bd01b43bc01b00850d540090824009027c008205400701ec0071a8c345
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15552 : Nat.count occurs 15552 = 11890 :=
  @extend_checked_chunks 15488 15552 11826 64 11890 words15488
    count15488 rfl rfl (by decide +kernel)

private def words15552 : List ℕ := [
  0x43cc1c0bec22f050c07a050807a090407907e87af07e908507e475d248875c2bb80df0d1855a11b030a11ac03500e88f400e85c300e456e1c30d481c2c58a1600b3c160010805e40be2388bb207b495b14200000f0c2711c701751160306064408a178c2d0211ca90005c43a065843a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15616 : Nat.count occurs 15616 = 11953 :=
  @extend_checked_chunks 15552 15616 11890 63 11953 words15552
    count15552 rfl rfl (by decide +kernel)

private def words15616 : List ℕ := [
  0x125839f125443f0e2843f07280ce0de42420fe81280118a000114a00070049406fc46a095882c03bc5b51b102e00d24f130b1c0030b1800330807e23a4000025a800036a091e162000010fc21a06d511618001d6077c57e17d009117d002d194802d19483ba19443b90a804fe043c4fe
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15680 : Nat.count occurs 15680 = 12014 :=
  @extend_checked_chunks 15616 15680 11953 61 12014 words15616
    count15616 rfl rfl (by decide +kernel)

private def words15680 : List ℕ := [
  0x31e82ce0bd8ea001ac1d8096c1d704e01d704e00870a4c89d0a4c07409246f409208f13afc1c900006d011e047b07900820e900ba09f0035034003401200341eb817b187815f16d8a7a07c80dc02c022c02c07b902bc16302ac28916407b827a00ff1d0851507600d900980d8235c39f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15744 : Nat.count occurs 15744 = 12077 :=
  @extend_checked_chunks 15680 15744 12014 63 12077 words15680
    count15680 rfl rfl (by decide +kernel)

private def words15744 : List ℕ := [
  0x1642ce01601db07d415e077c0fe0f002161a004170f5871c0528b3b052472f05243a70500200050035019dc0ba19741ad04440d02a0806c03f4d5c1c7433b03645b2191014704680640e2432b2e5857427b45741b2c29c01dc18801dc31501d863f01d41400ce017c0cdcc9817485a1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15808 : Nat.count occurs 15808 = 12141 :=
  @extend_checked_chunks 15744 15808 12077 64 12141 words15744
    count15744 rfl rfl (by decide +kernel)

private def words15808 : List ℕ := [
  0x5e902e01b021b182c01621ec62808143630470ae901d0ae801d0b7301cc62009680f002f80ef02f40ef02f407b02f00391cb0578228c3620bf01040c58126173c2b50dd42b40724a36052c467052c1eb06bc08106bc08006b81e93110b061de900122d0b4e12485270168bf70168a7e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15872 : Nat.count occurs 15872 = 12205 :=
  @extend_checked_chunks 15808 15872 12141 64 12205 words15808
    count15808 rfl rfl (by decide +kernel)

private def words15872 : List ℕ := [
  0x82c04d082807525bc074172810625b86ed3e7848008c424601e021b496c18e1b400001fc8a77030c0fc1cf00fc09500fb39640fa34580fa34580f90b4404d014c431377c43107643ae076076010dc64410d81213de848a3b6000f03981a220fc382030c382030cf47030820303046bf
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count15936 : Nat.count occurs 15936 = 12268 :=
  @extend_checked_chunks 15872 15936 12205 63 12268 words15872
    count15872 rfl rfl (by decide +kernel)

private def words15936 : List ℕ := [
  0x4b84080000408143400025e80a216a06bc10c85b21c909dd1c8c88927bc60e0e2460e0e24207053820621843f607fcd8b11700c00dbc0bf16c031804803da23942e524102ba1a84238307827518680181ac82741fc80662f24202247c97c000028a31a4831226c336226c336082c335
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16000 : Nat.count occurs 16000 = 12329 :=
  @extend_checked_chunks 15936 16000 12268 61 12329 words15936
    count15936 rfl rfl (by decide +kernel)

private def words16000 : List ℕ := [
  0xe7012d0e7012d054412c104000a1040277103c0d716980d702a00d602a057e023c831029c5960a4836b07c8354009041a1b8c0981b8c8a0005814612e014628649a90d90cf70354cf70cd4603149c30012380e818500e8184c0e70f844950f8421b0b2c2090b2c20904bc00c04bccc3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16064 : Nat.count occurs 16064 = 12393 :=
  @extend_checked_chunks 16000 16064 12329 64 12393 words16000
    count16000 rfl rfl (by decide +kernel)

private def words16064 : List ℕ := [
  0x82421a0bbcd4007f440705c01470f4c2a015382a0011429f01a029e11744ca2944064139c9a730f855d05809db0c7c52130f40151ed801521e018537a494335184fb15142400cb424015480a608540cf085451f00540fd0ac487a0ac445c0ac010d021c54212604741260473003858c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16128 : Nat.count occurs 16128 = 12457 :=
  @extend_checked_chunks 16064 16128 12393 64 12457 words16064
    count16064 rfl rfl (by decide +kernel)

private def words16128 : List ℕ := [
  0x12b860a13e443e0d7c1221ad003a0e3003922f053c17482ae390053b16a4634260cee21a3452d1d543b51d5455205f002a0a9402a0e5c0293e345b8256005a393405908b80f70afc0f70af869c0dc80c30dc47730dc4221074c9e500a4d7900a47fd00a0d78009c37a082837a0824379
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16192 : Nat.count occurs 16192 = 12521 :=
  @extend_checked_chunks 16128 16192 12457 64 12521 words16128
    count16128 rfl rfl (by decide +kernel)

private def words16192 : List ℕ := [
  0x22f09183f5ceb0076c53011603fd1ec851804e451804e009104e076e04dc5c210f850c055c25e055c45a05583450df03440f605dc146048a0a507aa0570374056c0c9021c1280a2c3720b483720b44051180826511443390f40a4411402a709545d511c43ca0f843c905d84d913ec60a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16256 : Nat.count occurs 16256 = 12585 :=
  @extend_checked_chunks 16192 16256 12521 64 12585 words16192
    count16192 rfl rfl (by decide +kernel)

private def words16256 : List ℕ := [
  0x17806ab034c0aa034cbac03480000344585036c5c70b945c709bc5c6158c5c60ef45c500f86c014b80b6123c08e191037708801be22900750cfc0750ae4074099838016d02250cc041516cc0ab033d095033cb5a03381c400007c3001410c1fd80ed00540871b7c05115940510d98065
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16320 : Nat.count occurs 16320 = 12647 :=
  @extend_checked_chunks 16256 16320 12585 62 12647 words16256
    count16256 rfl rfl (by decide +kernel)

private def words16320 : List ℕ := [
  0x2b1cd7126b400a17f843a029043902442511e304380e784370e781f836d438802283ee48645db1dd80f80518226005089705400bd1754846110cb0208c02350e7421a0a2c21a1118219127cab21240c7228d403d0dd4be2165c5c0070c5aa008847c008847700840fd06240fd35846f4
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16384 : Nat.count occurs 16384 = 12711 :=
  @extend_checked_chunks 16320 16384 12647 64 12711 words16320
    count16320 rfl rfl (by decide +kernel)

private def words16384 : List ℕ := [
  0x70818602b42c300002c2000000007c448d30580e126341e013481df134864b00b464a00b464a1ff435d1f0035c22d4b0c364c171334017041603062650f6e01f405907a041605845eb0580047128466212680ec126826911b45a1131460d0f70239014439e014005401403c30e8c847
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16448 : Nat.count occurs 16448 = 12772 :=
  @extend_checked_chunks 16384 16448 12711 61 12772 words16384
    count16384 rfl rfl (by decide +kernel)

private def words16448 : List ℕ := [
  0x19d433727dc0bc27dc55c2c742582d182aa07dc2a9126c2992d346882d343e5158c1cc01103e4101c02710181290808219037829523f803026785de0a340a31040f4d0de50bb03ec11005441100ddc2f20ddc22724c42a92399037011c0fe0cac0fe06583610ca88a20a5c99e070c15b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16512 : Nat.count occurs 16512 = 12836 :=
  @extend_checked_chunks 16448 16512 12772 64 12836 words16448
    count16448 rfl rfl (by decide +kernel)

private def words16512 : List ℕ := [
  0x6f84b803a84b802e84e701f420a01f420a00901690e5cbe52e380002e381991d18ab412942350a10bfd0a5019e04cc8b70a484d9179056403b416600901650c541650b5c09136987520428751136875009188a7223c33904603af0f3c2580f38258077c25702107c43d342680380098
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16576 : Nat.count occurs 16576 = 12899 :=
  @extend_checked_chunks 16512 16576 12836 63 12899 words16512
    count16512 rfl rfl (by decide +kernel)

private def words16576 : List ℕ := [
  0x2b836a02b83690b9835e00f44fe05d44fd03a89aa03a85d60230176022c46201dc46704a81a40e481a40858000041875511387550860774101c20b0645031064023d07f040f0d080a00a5c17e027027e081486032d84020c9c5b91f3428c2ab491807ac0d907ac05a07a81100078276
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16640 : Nat.count occurs 16640 = 12962 :=
  @extend_checked_chunks 16576 16640 12899 63 12962 words16576
    count16576 rfl rfl (by decide +kernel)

private def words16640 : List ℕ := [
  0x72c0e9072c46c072809a0dd815d09a4149117c037117c03711a007811a0dfb01f4d3d119c50101741cb01741ca0d4c0f808480f706e41d908448b8003914d00382b915e85b11c181c909943950bbce31084ce30036892203f818e06743770d447190438498043832401545360154a24
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16704 : Nat.count occurs 16704 = 13026 :=
  @extend_checked_chunks 16640 16704 12962 64 13026 words16640
    count16640 rfl rfl (by decide +kernel)

private def words16704 : List ℕ := [
  0x914a9d288039d1fe015a1fe024e01fc20c01fc20c01f820b01f419d07b41fd08c873a03444c903b41ef18642c422741bc28440fb1a342341dc8234088003b01e00451d7c22d0c0022d22547910f5487c0edc2bd0ed866d17cc1f012b87c81ae903404007a3304c1e809f81301bc0373
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16768 : Nat.count occurs 16768 = 13090 :=
  @extend_checked_chunks 16704 16768 13026 64 13090 words16704
    count16704 rfl rfl (by decide +kernel)

private def words16768 : List ℕ := [
  0x56c0181abc7f80f600b2150c0b11508b741b040001b001511fb815113501501350659028c593063c92c00000382eb803805200f32d9896a15940ba03480b903442c735d035e0ae035d0ae07332604733143c7321b94133238413306c806706c806720fc1311ab413013a035f3acd298
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16832 : Nat.count occurs 16832 = 13152 :=
  @extend_checked_chunks 16768 16832 13090 62 13152 words16768
    count16768 rfl rfl (by decide +kernel)

private def words16832 : List ℕ := [
  0x9f020c05b800d0ba004c0a0804c2b40000046c23504a02391d3411711202bc15f0283011c28340e02820b0428204a83700b010ba00989a300980a814c83a0047064c04706c9046c6c82ca80df23781db044d23002744a02aec43b0030636002c2e602e44ac01f402101f40d601f039f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16896 : Nat.count occurs 16896 = 13215 :=
  @extend_checked_chunks 16832 16896 13152 63 13215 words16832
    count16832 rfl rfl (by decide +kernel)

private def words16896 : List ℕ := [
  0x86cba406045c91bc86353c34959022895915882ef158803f042c03e158003e2b582af33a46d621b0ca905cc45304d872d04d851c01fc1fc06cc51b0474217047421704702160470215046c28a057c7a4379c8310ad88a8099c7992148798001400000144380010e34000cb0d383070d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count16960 : Nat.count occurs 16960 = 13278 :=
  @extend_checked_chunks 16896 16960 13215 63 13278 words16896
    count16896 rfl rfl (by decide +kernel)

private def words16960 : List ℕ := [
  0x287ce002435b3d3034918903481cd014306c82040a802030b08202109869710949710ba81e102241e101c051222282ab15bc39d01a808422400840dfc4cd00003e1093406309307dc10ec4bd014040e1a2432f198485a1a20feb1a1caf11a1cd6c0cd81370cd811c025c55c0ba4142
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17024 : Nat.count occurs 17024 = 13341 :=
  @extend_checked_chunks 16960 17024 13278 63 13341 words16960
    count16960 rfl rfl (by decide +kernel)

private def words17024 : List ℕ := [
  0x1ee0573079810407980d90a14529027875a17000db170013916fc138047c13826701370710136070c0dd02ac05209d0052039c1ee1f24170295c8f9425068d42500e21e2c10402d046607b414a10d028a15e464e0c1ca690c182e00cc400f04e400e13e846c13e886713e41660028166
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17088 : Nat.count occurs 17088 = 13405 :=
  @extend_checked_chunks 17024 17088 13341 64 13405 words17024
    count17024 rfl rfl (by decide +kernel)

private def words17088 : List ℕ := [
  0x17e828e17a031307083120708312122c23c343c11d2b803f834344fc03e42d5085002525480250c2000a0c2005426e42fa122c7ce12288132fac25f144064404381320c6c132143c131078c3061a844f610ec4f610ec4f50bc82e708682e602fc2e602fc1ea02f82fa003438a1ee007b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17152 : Nat.count occurs 17152 = 13469 :=
  @extend_checked_chunks 17088 17152 13405 64 13469 words17088
    count17088 rfl rfl (by decide +kernel)

private def words17152 : List ℕ := [
  0x2f8c4df2f8c43e2b1815204c862005a019411bc37500b837400b84a2289006800446330840632109c1f607740920774214077066722f837917ccb040a393b3179422c113c4631eac289166c05906d40590930e2c06581a006581a00f9419f0f9444908dc36200000990a544f904dc1ef
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17216 : Nat.count occurs 17216 = 13532 :=
  @extend_checked_chunks 17152 17216 13469 63 13532 words17152
    count17152 rfl rfl (by decide +kernel)

private def words17216 : List ℕ := [
  0x13d8a1c02ec3ee02ec3d602e814202e414106585830654e390324235210c9bb0be09ba05345b5012c2ca012821801281a1117809302f003302f003300b809102e809102e8090351409020741002fac17d19b459206b0592127025a026c02513180300d1484e07490b30230b9e21784df
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17280 : Nat.count occurs 17280 = 13596 :=
  @extend_checked_chunks 17216 17280 13532 64 13596 words17216
    count17216 rfl rfl (by decide +kernel)

private def words17280 : List ℕ := [
  0x1704445376c409376d0df01202dd12cc9c63764b7b0e8c27d182c36415dc36304c41ca04c42e704c088804bc27e3a7061322807e23500821021864e02193a7018c42e037405b0a9805b0e2804e4e8cbc037fc7d6132415e366c2da023c4dd0238112023822902340c603ac1b3086c11a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17344 : Nat.count occurs 17344 = 13660 :=
  @extend_checked_chunks 17280 17344 13596 64 13660 words17280
    count17280 rfl rfl (by decide +kernel)

private def words17344 : List ℕ := [
  0xc7012d0f544aa17c89901c60c4209581a10be01f60f2807b0f2855e037c3e02e9093600a01740c54626046064e02d07b8299029c332429c084c0b7084c50e018c22106c8221225443c1e8872416090ad086408207c42da130c4aa13084a915885750a3041f11d05050918123165c123
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17408 : Nat.count occurs 17408 = 13724 :=
  @extend_checked_chunks 17344 17408 13660 64 13724 words17344
    count17344 rfl rfl (by decide +kernel)

private def words17408 : List ℕ := [
  0x161826e05ec5d109100fc29d46f81d1414901342ad189411740d80a900984e406984e4037c4e3037c4e30b8c2900b8c5960b88a7a22b4f1e02981fe1f6035b091424e0914030386c24d073c2cb073c2cb02bc4b413794671e8c1ed2cfc07008f406f2df09fb0de45a60a401f01b800e0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17472 : Nat.count occurs 17472 = 13788 :=
  @extend_checked_chunks 17408 17472 13724 64 13788 words17408
    count17408 rfl rfl (by decide +kernel)

private def words17472 : List ℕ := [
  0xa3001f05e012b29a413417cc133012c133050413211e00a011dc0a029e009f061c0e705ec627034c93f018105c13110981fd49431fd448611304860a9848501806ae41046260f4434008e46f108e09321a803e70c043aa05903aa042002d2c383a802dc03c33b003b264474b0a3c825
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17536 : Nat.count occurs 17536 = 13852 :=
  @extend_checked_chunks 17472 17536 13788 64 13852 words17472
    count17472 rfl rfl (by decide +kernel)

private def words17536 : List ℕ := [
  0x2e2846d025014d0250335024c78100308ed029c8ec029c8eb029856d2b8456d2b8402c12e41ae12e41ad0c201ac178c21d083421c1ac829010dc1dc1d889b802a431a12482300eb02300eac1082840285030049822f81aa049d01c1f4846f133846f133446e16bc5cc0fe819b0a340e4
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17600 : Nat.count occurs 17600 = 13916 :=
  @extend_checked_chunks 17536 17600 13852 64 13916 words17536
    count17536 rfl rfl (by decide +kernel)

private def words17600 : List ℕ := [
  0x21200a90bd009200480920048000004446004944600494366049057c2ac813304f80df39c802b1d7002a3a44441033044112384400c6c5d1089c0da1c341410af027d0af014e14ec2120d8ccc8159049803f822104445f00988e03084405a0b38059108078e0729290014417a267009a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17664 : Nat.count occurs 17664 = 13979 :=
  @extend_checked_chunks 17600 17664 13916 63 13979 words17600
    count17600 rfl rfl (by decide +kernel)

private def words17664 : List ℕ := [
  0x1cd1c3c0d520b01fc20b055d0a0c55d0a0c14a033405104b840d04b44290b244430b242a001b810e0bfc15c233ccea0418760146854d08583e208b00e507f06301d8840909800b527a40b502845320280553102866f10244c6008445f008445f008045e007c45e21241cb1ce40a9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17728 : Nat.count occurs 17728 = 14042 :=
  @extend_checked_chunks 17664 17728 13979 63 14042 words17664
    count17664 rfl rfl (by decide +kernel)

private def words17728 : List ℕ := [
  0x1b9817d0010185212818409c40710e980751f2c0751ee007424705d5159801e04ec01e04e801104e85a704e41b504e41b504e0a682364572188c459051045925b459925b02fd03f85b203005b102fc5e702fc37908d06040c786042158603215463e026813a026813a00983c61cb03c5
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17792 : Nat.count occurs 17792 = 14106 :=
  @extend_checked_chunks 17728 17792 14042 64 14106 words17728
    count17728 rfl rfl (by decide +kernel)

private def words17792 : List ℕ := [
  0x41c08a24fc04d12241c0122425f0f2c5f309d802d05c002d422c0be15501f7061421c0978c331af80e308e421122188340404eda0ea01ef00e85d100e812d00e40bc12906eb1eec6c40f780b310e8991227499003e42a603e02651f0010e0c010f30b3023517f82d60df83e71f7817d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17856 : Nat.count occurs 17856 = 14170 :=
  @extend_checked_chunks 17792 17856 14106 64 14170 words17792
    count17792 rfl rfl (by decide +kernel)

private def words17856 : List ℕ := [
  0x2f3410e1da410e02d410d048c1b3030c2a6030c16903082b100005d51108000136c0bd05203ee13680d713649ed0908d6709083510914134120c0cb085456a08b00360e1c0363b44035214003424000341b1803323fc3c709780bc08080bb0d9c2702c401b9000013800001370420137
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17920 : Nat.count occurs 17920 = 14230 :=
  @extend_checked_chunks 17856 17920 14170 60 14230 words17856
    count17856 rfl rfl (by decide +kernel)

private def words17920 : List ℕ := [
  0x34c0090f280080f244120db041212c041124dc92f0fc533002b121d1238e6205707301a70c5f0e3c5511de055106ac55015e455015f00ac0938095026009407dc5a20d305a203384950ee0495390c4940ba44940d600d911d400f091ca0f268c2ca09b888a0448889153c2261e684b5
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count17984 : Nat.count occurs 17984 = 14294 :=
  @extend_checked_chunks 17920 17984 14230 64 14294 words17920
    count17920 rfl rfl (by decide +kernel)

private def words17984 : List ℕ := [
  0xddd02f0be00cf0d28d69013c5f302b46f802b43fb16a00d952b40d932700d813243e3132000c187844b18ec10823641070ec410706b00c609180c60914db4169cdb3067107d03acf4c066d2c0066850c085c0e703e40e603e01f812a41f70ccc0ab11dc0471c4c78305341e90534009
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18048 : Nat.count occurs 18048 = 14358 :=
  @extend_checked_chunks 17984 18048 14294 64 14358 words17984
    count17984 rfl rfl (by decide +kernel)

private def words18048 : List ℕ := [
  0x3881d22570c170948114005411400541130ed45f008c43d50e9c362085c13902482f3085875001a46080ad093a07f482907f4acb0cfc6f817f00c313780c311b40c24b900c12b780e7143001051b0b12059d3e8010028b010088a1ad81e603952021710a0924402c8243c2c721ec7b9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18112 : Nat.count occurs 18112 = 14422 :=
  @extend_checked_chunks 18048 18112 14358 64 14422 words18048
    count18048 rfl rfl (by decide +kernel)

private def words18112 : List ℕ := [
  0x10454401047950410059079c5930be43710d2c59d38c820e1480b18246509004c0d362d1c022174c07a09a400309a400312080f500200f4002011408549970f6431401603140d3482c101c05a000017c2f9000f10b000f073c00e0bf046328404841bbc5471bf45471bf00fc11bc0fb
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18176 : Nat.count occurs 18176 = 14485 :=
  @extend_checked_chunks 18112 18176 14422 63 14485 words18112
    count18112 rfl rfl (by decide +kernel)

private def words18176 : List ℕ := [
  0x2e458502e011f0e9490a103030710306e602c81a61cb81a631141a52da05731e140ce22f021e370c1fb015009201504240e444190f0461a04646d50080bb207989a90ba86cf0338c690de014f012814f04801f703cc0c704f40c70cd81f609181f502a41f4091462109140c901080c8
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18240 : Nat.count occurs 18240 = 14549 :=
  @extend_checked_chunks 18176 18240 14485 64 14549 words18176
    count18176 rfl rfl (by decide +kernel)

private def words18240 : List ℕ := [
  0x48413a04806f20e8cbb4197041d014403e01440c501400c5037ca9a037c23d037896504505b910544d91050024105037b104c37b104837a11a477c10e448a0fac2344944234128414f1280f330964451050c0c705080c60508055023426108183b8066422a066084c066023b062c875
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18304 : Nat.count occurs 18304 = 14613 :=
  @extend_checked_chunks 18240 18304 14549 64 14613 words18240
    count18240 rfl rfl (by decide +kernel)

private def words18304 : List ℕ := [
  0x11d452f00001610e581600b74419133c26b133c26b019c26a0a0826902b426907980390798268079421407948f607902d6078c62707f85e8071452b071416c011052a02fc52902f86fc0750db605d807d32c8071433c8e30cb805817580881a440872cb438616c00cb0488385048813b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18368 : Nat.count occurs 18368 = 14676 :=
  @extend_checked_chunks 18304 18368 14613 63 14676 words18304
    count18304 rfl rfl (by decide +kernel)

private def words18368 : List ℕ := [
  0xccc5c80cc85c7070884111c423e11c40bc24800bc05a85d405a41170fe89a10be04ae0be076a0394c1201983cb02840c70280296179465b0b2465b0b2465a0b2038c0b1c38c0b1c5e4040858c03252a4040423d10b06930358692397447b13606910bc4107135c082135c08211d83b3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18432 : Nat.count occurs 18432 = 14740 :=
  @extend_checked_chunks 18368 18432 14676 64 14740 words18368
    count18368 rfl rfl (by decide +kernel)

private def words18432 : List ℕ := [
  0xe942b005b085b00ec2d5016033d07d816e07d442b199442a27e81241b5c124028810a3164571316490e02ec30021b437f08ac08800f8088175c1f81f0035818003b40818e8f0818a7e0814e7e0e505081f686ce108c580088801b00f000809d400734bc8d618cc8d52fe43e30ccc532
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18496 : Nat.count occurs 18496 = 14804 :=
  @extend_checked_chunks 18432 18496 14740 64 14804 words18432
    count18432 rfl rfl (by decide +kernel)

private def words18496 : List ℕ := [
  0x37a022d309422c2a1422c050810f05c06f405c0055010800e05bc1c105b8914020044103902b402fc65221508d702c8194252c2d6289c50c215c56301dc0961ae84131d404652c30112053411209680b00f7012904602ec18a809918a809918a4098192473e02dc5a114e40d10e940d1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18560 : Nat.count occurs 18560 = 14868 :=
  @extend_checked_chunks 18496 18560 14804 64 14868 words18496
    count18496 rfl rfl (by decide +kernel)

private def words18560 : List ℕ := [
  0x16bc71c027c278027c15a12fc15903b42eb281c2eb00602ea006026e09f0f790e183a50d8c01905b83a421083a3066cfee04ac1550cfc1550cf83f80cf899d0cf46e209083540bf80b6517c3742550bf9068c0e519101aa06f41a91ef847201300de012c3a916601a115982581594447
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18624 : Nat.count occurs 18624 = 14932 :=
  @extend_checked_chunks 18560 18624 14868 64 14932 words18560
    count18560 rfl rfl (by decide +kernel)

private def words18624 : List ℕ := [
  0x11824c011424b05bc24a206037828485c3076c6c7101476107886bb0e7858f09242a408c407e21d007e0af40e107b03b9028489d107801e16bc1ff020c1ff33201fe008ca6d4c4c0460eb843104943f40490c8404e87e608f41410d8014111b414005d889605bc139262c64e18482d7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18688 : Nat.count occurs 18688 = 14996 :=
  @extend_checked_chunks 18624 18688 14932 64 14996 words18624
    count18624 rfl rfl (by decide +kernel)

private def words18688 : List ℕ := [
  0x6583760bbd2150ff417500604211f4c18511b037e0d3c04f34500ec000029c036807612149e112141d51e1c1d52c841d40ec41d30ec43e517106f4116009d0a5c2bb0a5c2ba002006f14600971ab409705284a608182b510b030d10b0454082c351164835110b824d075824d3e6024c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18752 : Nat.count occurs 18752 = 15059 :=
  @extend_checked_chunks 18688 18752 14996 63 15059 words18688
    count18688 rfl rfl (by decide +kernel)

private def words18752 : List ℕ := [
  0x3c82572c904c3048cf3d23f402a27ec02a19d49bb0724e71010c01f28683350b580931bc429404bc29d038829c042029c14bc29b14bc0a314b80a22ef4692067827506783b8011825a011425a07ac232083c2b8016c42809bcebf037021c12e81e70cf81e60984172027c17204b01e9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18816 : Nat.count occurs 18816 = 15123 :=
  @extend_checked_chunks 18752 18816 15059 64 15123 words18752
    count18752 rfl rfl (by decide +kernel)

private def words18816 : List ℕ := [
  0x157861a2a90b1b1b40708059483d02c059714a8b7b00584f000581dd00888f419e894e0f8c2750f8c27400002741e7827313781cd0974743029029a0290282028c35124640982f9c0981f300970488655048465508cc0d606b830506b812906b41290f606d5093c6d42bb81cd03cc68d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18880 : Nat.count occurs 18880 = 15186 :=
  @extend_checked_chunks 18816 18880 15123 63 15186 words18816
    count18816 rfl rfl (by decide +kernel)

private def words18880 : List ℕ := [
  0x291003d128c03c146c59314687ce19dc13f1f9c2b61edc18014280951ad884e185484e14f86e407141f41628a08047c2a406f035d1f2c20c1a7020c08fc20b14ccb1b1f4859c13a89d409a445a0f205200090163283c1e702e46360390969038ca45016421d08f83fb08f85ed181461b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count18944 : Nat.count occurs 18944 = 15250 :=
  @extend_checked_chunks 18880 18944 15186 64 15250 words18880
    count18880 rfl rfl (by decide +kernel)

private def words18944 : List ℕ := [
  0x1e021117644a209f04a229c878b17d80bd14040bd121817712181761214d88121028f12100f100ec6d200ec40500e852c00e826701d072405f01ed1b4c5bd360472240d00de12a80de12a440712a42870a484b50a484b408c43be0a4016f16e416f04c81f600881a01b541600a2c03d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19008 : Nat.count occurs 19008 = 15314 :=
  @extend_checked_chunks 18944 19008 15250 64 15314 words18944
    count18944 rfl rfl (by decide +kernel)

private def words19008 : List ℕ := [
  0x289862f092830532c0537340453603f4745028c32315741080bb008d0bb008c01490f416e80ba2b4c20c1e981723eb82b046202af30402ae303cb30136cb3e0e340620e3001d00b002300c002224a802109804d8051c7ca051ca54051855a0514aca11fc0510ab005100a4050134cbc2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19072 : Nat.count occurs 19072 = 15378 :=
  @extend_checked_chunks 19008 19072 15314 64 15378 words19008
    count19008 rfl rfl (by decide +kernel)

private def words19072 : List ℕ := [
  0x16084500c349630c343710c3020b0cdc00804280080428007042400712043130220313021c312464c311104031120e031020dc6882d3491c014c2dc0148292097c74117ac95c11a084e186841118647781bcc00e20f81ec20f8c7601fc80301f85b8081426f143410c00404aa0ff4055
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19136 : Nat.count occurs 19136 = 15442 :=
  @extend_checked_chunks 19072 19136 15378 64 15442 words19072
    count19072 rfl rfl (by decide +kernel)

private def words19136 : List ℕ := [
  0x1d100c41ec80c30b240c301b40c201b028c194828c204c1d842b81291e6828a21c022501fc1370bcc09612087c20c589c2056004017ac04009c41f217a867710e0000022402f037c0800d0043d063cb260958000102835503cc3e40b243dc01f848120746d51bccd6d1fac5c63a089ef
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19200 : Nat.count occurs 19200 = 15504 :=
  @extend_checked_chunks 19136 19200 15442 62 15504 words19136
    count19136 rfl rfl (by decide +kernel)

private def words19200 : List ℕ := [
  0x110050044c050044c04f1fdc6c114b0ab50c7c6fd0d7020e379020d198403a06286441f00258028447106ec19502b419521e89cb087847608790101dc83de089c4ed2b18945072c02e021802e315002d0e4402c13785ab127084118986b7071448f071483f055400504e427504e00c4
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19264 : Nat.count occurs 19264 = 15568 :=
  @extend_checked_chunks 19200 19264 15504 64 15568 words19200
    count19200 rfl rfl (by decide +kernel)

private def words19264 : List ℕ := [
  0x3443d603403d60b2c3d544fc3d40264f4602603cc170816212847b0031006c1280ba4127c1c816b81c70e54d89026c303026c008026800810902de02c03051d644360b1872308ac4e108ac5fe1a903b821180e504b03b704b03b6224c43f07ec14a0a701dd026c0230fa06050fa0127
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19328 : Nat.count occurs 19328 = 15632 :=
  @extend_checked_chunks 19264 19328 15568 64 15632 words19264
    count19264 rfl rfl (by decide +kernel)

private def words19328 : List ℕ := [
  0xb441be03d4f0c40e42ab065c0bc1e7c2cb01c40fd0d902ca04c422a01042780c9ca9711201630d5c2d2045c2b916f00891db801322a058f02d821102d4443001c9c1001c06d0ec406d124806c1de806b36d83bf0d2d066171d69d04e808922b03791be895421a44e521a02e503442c3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19392 : Nat.count occurs 19392 = 15696 :=
  @extend_checked_chunks 19328 19392 15632 64 15696 words19328
    count19328 rfl rfl (by decide +kernel)

private def words19392 : List ℕ := [
  0xc2c64d081064c00a81d60b542cf12942ce110010c10f02cd2e043ad06343d408242fa0e3856705c055a0fb45660fb40d5045c68f19540b110205410be402d2a943090334028047c028057c027057c7a40578abc05744dd111ce8e02181a80ea8159000c3a010b4660044c57a14d8494
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19456 : Nat.count occurs 19456 = 15760 :=
  @extend_checked_chunks 19392 19456 15696 64 15760 words19392
    count19392 rfl rfl (by decide +kernel)

private def words19456 : List ℕ := [
  0x50c264252c8d10b588d10a700fa2224a9a3c44e19043c50702102390c006c8196c0a6028818901a018901a04a111480e52c9c0e50720332190c7bd0574f2706000491d8c5a31d88c050ebc81e02e4c0302e41b10aac2b505dc7bd0fa8057035ca44344c741048001b047c01107ac0f6
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19520 : Nat.count occurs 19520 = 15824 :=
  @extend_checked_chunks 19456 19520 15760 64 15824 words19456
    count19456 rfl rfl (by decide +kernel)

private def words19520 : List ℕ := [
  0xd70142078c08f0dc00462d94b3e2d90eb00090ebe049037f4d94b020eb85370a0c1520a0c1510a0817c0a0425e059007e05901fb04109b9024c05a024c05906a40590c300583bac02304a002204a02ab049c65b084c1bf1e3417315342ba0d6848617cc4861a0048534904840d90264
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19584 : Nat.count occurs 19584 = 15888 :=
  @extend_checked_chunks 19520 19584 15824 64 15888 words19520
    count19520 rfl rfl (by decide +kernel)

private def words19584 : List ℕ := [
  0xf04dc502c832f0a080160fc02371a402371a402ad0934197056416f05603fe1d24cf90a941321ba52f5197c5fc24f00e5026c0f5044033244607340640cd7159869b1de820114f020109142de1c3089919f48292e5c8290e080f00c7c0f004700ef03f028e12888d2128414306b0142
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19648 : Nat.count occurs 19648 = 15952 :=
  @extend_checked_chunks 19584 19648 15888 64 15952 words19584
    count19584 rfl rfl (by decide +kernel)

private def words19648 : List ℕ := [
  0x132c3dc01c807f01c8a9f01c40aa1adc0a917040a914682fd06144740f646b103ac22320a061a02704d6073c391095039109503900dac22c08f00c319e8be325dc51317c40db3be405e221405e02fc05d0c8c05d238805c2af005b058c05b006805a0064af310c455721945021bf80cb
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19712 : Nat.count occurs 19712 = 16016 :=
  @extend_checked_chunks 19648 19712 15952 64 16016 words19648
    count19648 rfl rfl (by decide +kernel)

private def words19712 : List ℕ := [
  0x16341b517fc20a136c2f00448eb90448c92044415f1a8034911000fd1a7c9160b7040705a41c712fc03918b08100258b2216ecb2207246f81518318151422c2f881e1124851c27d85c70314f66006c1f606e80b119e813b0c1413b451c13a00f01393be41c64118d6516243d3132c86b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19776 : Nat.count occurs 19776 = 16080 :=
  @extend_checked_chunks 19712 19776 16016 64 16080 words19712
    count19712 rfl rfl (by decide +kernel)

private def words19776 : List ℕ := [
  0x120c8ca117422402f010b013437200149cf02ecc020500b8c0f38b8c16ccb8b033c078161870504b070403200430bdd24905cc54341f06010d0c9510ca09511c2849e0a987b703c48350a94562052859f05246430bc829517ec02e08c892e08c892e08c41fa00f417e036817e243c17d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19840 : Nat.count occurs 19840 = 16144 :=
  @extend_checked_chunks 19776 19840 16080 64 16144 words19776
    count19776 rfl rfl (by decide +kernel)

private def words19840 : List ℕ := [
  0x11201a919082680c9053c08d886808d8b0208d4dd80914aa5112c0920018092044c091153c47009900ff1538399487c52b4f1c2144f185b705045b70eb43290a286b517c012407acaa007ac3a71c1cd87028015f1b5015f1d6415e182015d312141b22b07a104987a0042023d02b8902
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19904 : Nat.count occurs 19904 = 16208 :=
  @extend_checked_chunks 19840 19904 16144 64 16208 words19840
    count19840 rfl rfl (by decide +kernel)

private def words19904 : List ℕ := [
  0x17e406217e00621da840a16a41280d1438402000a5184c29d2ff07832af841003e008930bc0890de88e50124e960ff4e1a010c9ba0ee834515c80aa270014b0e8921709081aa04007a90688a9e12c041109f4e4c074c1b708b009f0bac337012033601200e5011c54302183fd11241c1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count19968 : Nat.count occurs 19968 = 16272 :=
  @extend_checked_chunks 19904 19968 16208 64 16272 words19904
    count19904 rfl rfl (by decide +kernel)

private def words19968 : List ℕ := [
  0xe2817002c09de02d0fd2091c2103c3c0270238389270002d136030e13606c8003040000308b012948b004d4c3404d02c602982c610dc8b6027d39a027c3a519cc07401f807401f402d012002d0230c0d100cc0d03600181704017170001712900160aa06c51dc46c403b8b3d0268fb6
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20032 : Nat.count occurs 20032 = 16336 :=
  @extend_checked_chunks 19968 20032 16272 64 16336 words19968
    count19968 rfl rfl (by decide +kernel)

private def words20032 : List ℕ := [
  0x4980d8247080d1e5c08948e427845482781dc805b34c805b332c05a067c05a123128f386406329ac35e003475c003475b0030d84002c1ea0e981ea08681e910281f7102803a1d641f50ba46d804d40760ba015c0188acb030919203080a503042c303049bd030023202fc3213018170
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20096 : Nat.count occurs 20096 = 16400 :=
  @extend_checked_chunks 20032 20096 16336 64 16400 words20032
    count20032 rfl rfl (by decide +kernel)

private def words20096 : List ℕ := [
  0x8580c81ab800710200311a940310914030092441949e02ba26b020211a07650a6c055001408b001408a001001b262c05009c002209bc1760e80038129c0370844505130c6fb0de445e0f7845e0f7445d0f7045c1b700ea00f00ea00f006700ec1a205d41a105d01a12d181a00410a04
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20160 : Nat.count occurs 20160 = 16464 :=
  @extend_checked_chunks 20096 20160 16400 64 16464 words20096
    count20096 rfl rfl (by decide +kernel)

private def words20160 : List ℕ := [
  0xc3c19b0c3846915281a501c00d802380d8023401d00f021a18180b61814abf221003d14580c0220c3b108789a103604ab036077a06a4da72650c84102c03901f003801f0ebc095441209500c40dac11b0f9c11a080c11909d01cc04b432704b409b044009a00ac0b701c870a0a2c70a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20224 : Nat.count occurs 20224 = 16528 :=
  @extend_checked_chunks 20160 20224 16464 64 16528 words20160
    count20160 rfl rfl (by decide +kernel)

private def words20224 : List ℕ := [
  0x2083c700541b900502e30ae4b230d6c7fc08ec0280d6802804c40270000026179887c123873d19b016301f82140e00290093c5de0dfc426029c3730298330116836e11641b3089c40b089c6db03d40460fec81f0ac40a00cc09931f7c9920f1c992034c7b000fc3ff0c40114045c19b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20288 : Nat.count occurs 20288 = 16591 :=
  @extend_checked_chunks 20224 20288 16528 63 16591 words20224
    count20224 rfl rfl (by decide +kernel)

private def words20288 : List ℕ := [
  0x7483af38d441804c44c033284c002603b4097426a09703b31df843b0b3843b0b389380b349371f101370e3011b02385cb0e2c7a32cc125914b47d81eec01109d04300558430055442f0dec1eb0dd82f30dd43841a4c02529b4000006891d1da01d101141d10114b03011030504083c8
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20352 : Nat.count occurs 20352 = 16654 :=
  @extend_checked_chunks 20288 20352 16591 63 16654 words20288
    count20288 rfl rfl (by decide +kernel)

private def words20352 : List ℕ := [
  0x8c2be02d8220184c220180c15f19e0535172c269281400738dc0061d480f502180f5064498101843380b303380b3020132a420106b077706b08b906ace970ac4e9603fc4f71bd0efc1844621032c9ec184076d122842d0ea02eb0ea02ea0e9c0ac085037611bc376306045d416c164
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20416 : Nat.count occurs 20416 = 16718 :=
  @extend_checked_chunks 20352 20416 16654 64 16718 words20352
    count20352 rfl rfl (by decide +kernel)

private def words20416 : List ℕ := [
  0x38c0230ee40230ee002205906fa215c22712102273b3c04601000f600fc21724b821619f02b102603401c600c811200231c5c0c706e80c61f240c60d080c50cd4a760848257228ccb20f7c0cf04e44383b3c4373de85c52d18aed01e44e801e4464030c46407c41e7015430105300ac
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20480 : Nat.count occurs 20480 = 16782 :=
  @extend_checked_chunks 20416 20480 16718 64 16782 words20416
    count20416 rfl rfl (by decide +kernel)

private def words20480 : List ℕ := [
  0x3f00ab0018782052c2611b3053d1b3035d0b0035d008c91f0bf822310fc0470d882bc02ac01f0a741b902204150c942760c9021b297880f525828a00003af09783ae0ccc09c0ccc043091409409142ae091013a074c2050cac1ba302072d0ddcaa908bc1f70dd81f61e8c1440564035
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20544 : Nat.count occurs 20544 = 16845 :=
  @extend_checked_chunks 20480 20544 16782 63 16845 words20480
    count20480 rfl rfl (by decide +kernel)

private def words20544 : List ℕ := [
  0x194404412341a3252c10624dc1de1f9427208143f6003809300386160960152095c15210c4a1710c03630d3038355345e401d85e409a035a16384950b082190d7ca3b389830d1e7430d193c30c3e5827413fc27301f040d03f411a08b811a0e400ae037c0ad2f2c0ad07740ac03f40ac
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20608 : Nat.count occurs 20608 = 16909 :=
  @extend_checked_chunks 20544 20608 16845 64 16909 words20544
    count20544 rfl rfl (by decide +kernel)

private def words20608 : List ℕ := [
  0x18c02d10e8c1f118bc6b7064426119504ef011ca9202340990b9437007388b1045c0df0b500031840003183c96c2d8c00004e06ef0a286ae10b02f90a940a1188c2cc045000500781820d0c3a1028c3a10288ac5067c40c0bfc134014013417481332e7406e044c06d280c3b303fc6d0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20672 : Nat.count occurs 20672 = 16972 :=
  @extend_checked_chunks 20608 20672 16909 63 16972 words20608
    count20608 rfl rfl (by decide +kernel)

private def words20672 : List ℕ := [
  0x46947b5065c147065c4b90658b37263800f2088208118c65d1ad058a1acc1220a087700a0884328381170f8c0000660896007c36300893a9110017608ec17608ec68d182405f0cf405e44e044d07bc51901300f81bdc44f26fc67f5a143280bb016326041631598162004429020d0233
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20736 : Nat.count occurs 20736 = 17035 :=
  @extend_checked_chunks 20672 20736 16972 63 17035 words20672
    count20672 rfl rfl (by decide +kernel)

private def words20736 : List ℕ := [
  0x1e0c2cb2fbc7344e083e25e1409209a0098004c09704940970490096119c4610de08e9119841604cc2d106402d1064006a063c599094429b094022b10fc0a701340a618e01e50c2cab20c2c9720c28627146c3710254d2b039c417039c16d039841637bc01900c00182c080180e58017
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20800 : Nat.count occurs 20800 = 17099 :=
  @extend_checked_chunks 20736 20800 17035 64 17099 words20736
    count20736 rfl rfl (by decide +kernel)

private def words20800 : List ℕ := [
  0x8a411f08a013a011c13908b85ab11e45ab15f80bc2778483020c482156011413f466005cc663153866206d4447021444739500f631604451a851c029c85ec523437e3c6c3870c7000c0c6c0cc0c6c02c0ad8442089400f0ce10c802889d20dc09d120041a600cc07d00cc1a900c88b6
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20864 : Nat.count occurs 20864 = 17163 :=
  @extend_checked_chunks 20800 20864 17099 64 17163 words20800
    count20800 rfl rfl (by decide +kernel)

private def words20864 : List ℕ := [
  0x28871107d85e10058461082831418bc12716643ab16643aa166042102d84ba00a82000a001f7060847e078866403141d800909882c8020509280490cd438f0cd41320420327319c3103cc82eb01ac9a408381aa0834daf00403d227e41901a480db34dc0db253804f08e004e04e004e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20928 : Nat.count occurs 20928 = 17227 :=
  @extend_checked_chunks 20864 20928 17163 64 17227 words20864
    count20864 rfl rfl (by decide +kernel)

private def words20928 : List ℕ := [
  0xfa83ff0fa80c613c82f90a70bbd0df810e08c41a509244d20df45c40df05c4044019404404c209403f1093c016078c583022408402801781b9c1781b984800034241003459e10a85a8021c6f8021c2ba058c03516e409616e417b195c4e30ac41bf0ac41e033f00b112840b107dc605
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count20992 : Nat.count occurs 20992 = 17291 :=
  @extend_checked_chunks 20928 20992 17227 64 17291 words20928
    count20928 rfl rfl (by decide +kernel)

private def words20992 : List ℕ := [
  0x7383db07383da07343da05f426b3288a0931c02b633fc3dc402848424a82471f54a3e2c0c2f301a12a11d30362081022809c88310ae90761df87bc1df435513a833d05783c505743c4327461e0fb4d6226144c20a084c2105015910cc4fd022031109f47620ee80ea0ee40e90ee4aea
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21056 : Nat.count occurs 21056 = 17355 :=
  @extend_checked_chunks 20992 21056 17291 64 17355 words20992
    count20992 rfl rfl (by decide +kernel)

private def words21056 : List ℕ := [
  0x264148026012d34ec0a010441af104445a16841f016802d91cb0c351318c7518f0c7429fc5713bd42f711901e7118c2f607c82f50f08d410f0802a0f04987065c3050870985145079a00002ca02d043708b868e13e006d3b682bf075c2bf01602be0160042257816d0ec46d30e001a8
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21120 : Nat.count occurs 21120 = 17418 :=
  @extend_checked_chunks 21056 21120 17355 63 17418 words21056
    count21056 rfl rfl (by decide +kernel)

private def words21120 : List ℕ := [
  0x31e01841038183426051500981792f383b607f874d0dd824404fc39d029c411029c1920ac90bd16a573e34545161f800ab09f022c01dc3d010dc541256c54103e514c2c9061f178014726e01470b541df2c5c6b80158212015407916f407908d407808d18b308d062e054c3b9026454b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21184 : Nat.count occurs 21184 = 17482 :=
  @extend_checked_chunks 21120 21184 17418 64 17482 words21120
    count21120 rfl rfl (by decide +kernel)

private def words21184 : List ℕ := [
  0x7401861d041850d401663fe01e12dac4c6180c4774c2c0ce23f00cd1ed11e811007a4137888c083515a16644da3ad42a31f140ee31c00ed00e02a105f84e211584e1102c239115404811500471eac2580300645030019125b005801b022410d054917c4548018818528001852800184
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21248 : Nat.count occurs 21248 = 17546 :=
  @extend_checked_chunks 21184 21248 17482 64 17546 words21184
    count21184 rfl rfl (by decide +kernel)

private def words21248 : List ℕ := [
  0x215c4d029bc4d029b84cf556c85e017c1c005a00c818a00c80b6c29215d417f15d0088105808815cc81309400070ad00070ad00060acc332124021201a0ca9082468608240490e6c04901cc04806743f0067024106705f90b981dd2bec1dd11b42230d5804702bc222249cb9505e0775
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21312 : Nat.count occurs 21312 = 17610 :=
  @extend_checked_chunks 21248 21312 17546 64 17610 words21248
    count21248 rfl rfl (by decide +kernel)

private def words21312 : List ℕ := [
  0x134435213443510ce0351191435001b826f116826f0fa026e082000f033080707a4282173c14e173c0bd09d00c3062414c013cc61083c46301f00a30e445870a1c25426c818e108015f087006104b4247194c2e10d402e00bd00f036cc44e007c795158c542450c54207884d108642c3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21376 : Nat.count occurs 21376 = 17674 :=
  @extend_checked_chunks 21312 21376 17610 64 17674 words21312
    count21312 rfl rfl (by decide +kernel)

private def words21376 : List ℕ := [
  0x225c7cb17807cb0e3045010283fa05803fa02906693d606690cec92b1a643fc240c4ec0a387310b1c0aa02d45e62404a5609c834103a8d71045cb58045830e38504bf2c90a6b145007f0ffc84a0bec25208cc1010d7410105f810005f80ff0ee806f08ec07210442b80c002b813481bb
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21440 : Nat.count occurs 21440 = 17738 :=
  @extend_checked_chunks 21376 21440 17674 64 17738 words21376
    count21376 rfl rfl (by decide +kernel)

private def words21440 : List ℕ := [
  0x1ea4a781ea069b0e6429630493f222640c608c46e125dc15920d815920d8a6f04d427002142cf04d00d004d00bb03e00bb03e00ba072c12b145865d0e3854414b49ce1e583f627a43bf2bc436e0ab492d02ec17e16c817e008417d003c12c00381f800381c300341f7268818e0af815b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21504 : Nat.count occurs 21504 = 17802 :=
  @extend_checked_chunks 21440 21504 17738 64 17802 words21440
    count21440 rfl rfl (by decide +kernel)

private def words21504 : List ℕ := [
  0xaf04e900b814d00b414d00b414c00b014c08d414b08d032f05a85d010e81dc19f81db1760420095057e27d003a0ecc03a015c0e3015c0e355cc0e20cfc0e20cfc921002892123bc46d029c9ae2564c37110c0be110889e110889d0239203023953d023413e028013e4a142c00d182e3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21568 : Nat.count occurs 21568 = 17866 :=
  @extend_checked_chunks 21504 21568 17802 64 17866 words21504
    count21504 rfl rfl (by decide +kernel)

private def words21568 : List ℕ := [
  0x32c2b80524244178c0200cac01f275001f1ee402908f827308f820c0bc020c08841100658110065410f0e0c10e04c010e26cc0000ac400021cc15321cc27840e40270cc0018068820f03500a60e387041098e003ae000819949fb16d81fa05640710360071039006b0af43a10af4864
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21632 : Nat.count occurs 21632 = 17928 :=
  @extend_checked_chunks 21568 21632 17866 62 17928 words21568
    count21568 rfl rfl (by decide +kernel)

private def words21632 : List ℕ := [
  0xcb443716206af23e46c014f83eb20ec300264030008d42ff08f408e024891043ec48903640c203640c2017419b0360363035c3620e4417a0e407ff0e08bcf10fc98a123c03f087052e159425f148825f05c4218098ca87098c3431ec0342312c27b312c0283df42b901502b90528288
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21696 : Nat.count occurs 21696 = 17992 :=
  @extend_checked_chunks 21632 21696 17928 64 17992 words21632
    count21632 rfl rfl (by decide +kernel)

private def words21696 : List ℕ := [
  0xa40db00a41bb13a81121e8404d0cc808a0a4841803907f50d506b607d051f07cc0ae1a5c5bd3120f2621a40f000600f00c8833d103433d064031b440c11430e8ca6054828b0288ca503bc1170bec1170bec3990be81e41fc863a17983a80170b88052c6be054035a030406c0cb83a3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21760 : Nat.count occurs 21760 = 18056 :=
  @extend_checked_chunks 21696 21760 17992 64 18056 words21696
    count21696 rfl rfl (by decide +kernel)

private def words21760 : List ℕ := [
  0x1ed20404f03ad16d41d00f4008416d01d422841d315884ad2fe027d1e4123719d47061d1cf211d180cf23f83f2152d269152c0930c4424f15285d2152449d117c1210758c3a117888c3514d8449e00d208300a4082cb8c082c4b21e2402120a8020351002013542ca053c3a4053c0db
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21824 : Nat.count occurs 21824 = 18120 :=
  @extend_checked_chunks 21760 21824 18056 64 18120 words21760
    count21760 rfl rfl (by decide +kernel)

private def words21824 : List ℕ := [
  0x2c0064014c0640644269015806601541fe0154a4515042d215042d107a09de0308f11042c03d042c20503b805c058805b031077e0c4c14201a8fc0006827c12d427c015c7c1015c32504bc3251e281c80bc42af03dc2af07d01a407d08960098ca5009857124051e7030057c0300958
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21888 : Nat.count occurs 21888 = 18184 :=
  @extend_checked_chunks 21824 21888 18120 64 18184 words21824
    count21824 rfl rfl (by decide +kernel)

private def words21888 : List ℕ := [
  0x224480027c1b107a0c7816f90bc124c7540fcc2f004482fc03b8845044441b08c452224ac3c81db8147084818213cc1811de40710a201800a2042103a40600ec842022e00c810f04d013a4da007307ef07307ef07187ee0e44053000c0520664099096009809607a014a07a0069026a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count21952 : Nat.count occurs 21952 = 18248 :=
  @extend_checked_chunks 21888 21952 18184 64 18248 words21888
    count21888 rfl rfl (by decide +kernel)

private def words21952 : List ℕ := [
  0x2b847b04c437101780070ce40070ce00060fac0be0dcc9b70ddc1140e6c113083cdca083cb240ffc46b0c702dc04802dc10e026c4cdc5f035e47f7050825305042530d2012f13303f812a83f7209822c0cc822c23f04df16b8b860ab42050ad02790acc2da0e908fb02288340224480
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22016 : Nat.count occurs 22016 = 18312 :=
  @extend_checked_chunks 21952 22016 18248 64 18312 words21952
    count21952 rfl rfl (by decide +kernel)

private def words22016 : List ℕ := [
  0x8805a51110a1c02f54c202f0fc803d0fc819f0ea2218c84c0520b1f051c59d2784c3c1718c3c071ce733bd4e731f5c1dd44d01dc3adc21e0d186b22b8082213581ad3abc1ad0e5832d16f859d04e000c01e02602ce44c21738089173813e0c041cd09dc1cc05781cb0a901cb0a8c122
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22080 : Nat.count occurs 22080 = 18376 :=
  @extend_checked_chunks 22016 22080 18312 64 18376 words22016
    count22016 rfl rfl (by decide +kernel)

private def words22080 : List ℕ := [
  0x142c060074410a07440590a5857d24b48a403b0d150b6c7c80b681d012d01d012cc1cf0f7450702a466e02a466e02a05d90f0000708781d311887820ba0b6f26186472614507125c22a15a01ce2b0c1ce27ac1cd233c1103d2013c17700640d5413b03882351b285a719345a719345a6
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22144 : Nat.count occurs 22144 = 18440 :=
  @extend_checked_chunks 22080 22144 18376 64 18440 words22080
    count22080 rfl rfl (by decide +kernel)

private def words22144 : List ℕ := [
  0x1f407601f405e183412c0f1498f0bec33f087c26139c40d21ac443e1a7450209bc22f0a382c60d440b20d4479401d07931e284bd1d7cd6e11705ef0880082087c3c5190c76d167c76d13500db1114d801110d7f01d035301d0b6301cc47905e415505e43300df809512283232e50c5b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22208 : Nat.count occurs 22208 = 18504 :=
  @extend_checked_chunks 22144 22208 18440 64 18504 words22144
    count22144 rfl rfl (by decide +kernel)

private def words22208 : List ℕ := [
  0xe782d31398373139837328e005202e408e303c1fd142d0a411b44a70560071053407101980700bec06f14f414814f04f219202590ff82941c085e71b705e6248c55700a423900a423800a046c00a090c005c484005c26802bc08605f047c05ec24f0ed88af0ed47ce2e64077276c077
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22272 : Nat.count occurs 22272 = 18568 :=
  @extend_checked_chunks 22208 22272 18504 64 18568 words22208
    count22208 rfl rfl (by decide +kernel)

private def words22272 : List ℕ := [
  0x14200c8149c0ec143840d143822214341050dac63709544eb162082752781a518603c710cc07b16a41a00abc3c500583c4036c3c411a83c3215c5ac0b60bfa0f445fa01ac3cc15f03e3191c4302b5027a0f043a113c04240fe054e033854e13b80e2071437631bc073177c26909142d4
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22336 : Nat.count occurs 22336 = 18632 :=
  @extend_checked_chunks 22272 22336 18568 64 18632 words22272
    count22272 rfl rfl (by decide +kernel)

private def words22336 : List ℕ := [
  0xeb037b05780f4057803a083814c0e3c01300c076f1d7846d21c44561fe829a29d076d29a84cb32a08062124af42124e7400307e815ac26113fc0110f4c93d3234063048429c2df43ba0d1061b0808ea308a03040cd84fc113102705a8e4e1b240d50c8c1cb03101cb030c2cb12bc2ca
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22400 : Nat.count occurs 22400 = 18696 :=
  @extend_checked_chunks 22336 22400 18632 64 18696 words22336
    count22336 rfl rfl (by decide +kernel)

private def words22400 : List ℕ := [
  0x4bf879d2830fec4058af70150cc414e81340f00403097409800140980000097216460c2164272082838501b44d72800562117019906d04220db83c906f918727f573503411cc034020b0e0827e01cc27d0b2015b1a9c15a1a9859601e859501e433d35e829728802970eb40f90641120
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22464 : Nat.count occurs 22464 = 18759 :=
  @extend_checked_chunks 22400 22464 18696 63 18759 words22400
    count22400 rfl rfl (by decide +kernel)

private def words22464 : List ℕ := [
  0x78c5b41b44bfc1b64375074c04307484d607484d605884d505844d510542d3105410e138810e0bd02d10bccc7f0bcc6050d9016408b030d08b030d07bc30c0db41f70f240c529080c51a0068f119c65a16346731630672430c6720a5409c2bd0203098439a115cc891be8a9b48c530c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22528 : Nat.count occurs 22528 = 18823 :=
  @extend_checked_chunks 22464 22528 18759 64 18823 words22464
    count22464 rfl rfl (by decide +kernel)

private def words22528 : List ℕ := [
  0xcfc443028896f055800d2cdc00d1bd43b61bd014c1940075038c6a0034843920142e900e40b600e40ea0330076032c07606600750b880e80b88c051464369083814c11602d701d054a1c7045126b81d55eec1d40acc3070acc22f0ac80150ac44ab10201ff057806c0574196124c777
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22592 : Nat.count occurs 22592 = 18887 :=
  @extend_checked_chunks 22528 22592 18823 64 18887 words22528
    count22528 rfl rfl (by decide +kernel)

private def words22592 : List ℕ := [
  0x359c51f28c40731de40082108008262016915703b604103b6040c3b504c00cd1b903451bd825f202431c0bb42ce00881cc16780ac167462d11a8ea80b290db0114c29011437528481b50b341b505d80cb1aa8ff818700323e403523054304121468e07b438b1d281c1257c35b0cfc821
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22656 : Nat.count occurs 22656 = 18951 :=
  @extend_checked_chunks 22592 22656 18887 64 18951 words22592
    count22592 rfl rfl (by decide +kernel)

private def words22656 : List ℕ := [
  0x82c101082845c140409119580902decca40ccc46127ac52015b4a1127003fc0900cc9042103a37106cf2894399606ca04134c68b228c13b332804a0d4413a235070423502050d306ee2524e0c37080c80498fbc39d04b70e384b726e84b610401221040343103c3db078c0df3e50017
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22720 : Nat.count occurs 22720 = 19015 :=
  @extend_checked_chunks 22656 22720 18951 64 19015 words22656
    count22656 rfl rfl (by decide +kernel)

private def words22720 : List ℕ := [
  0x26045c025c1a317a052e02b819719dc3ea03e855003e83ce014018910740853d28120070413605781350eac13f083413f109813e08f47370e2c63f2c0435305b435305b00100c5401054684812fc02d3124026c07a8000123c3f3123c0390ddda1001082e8041c2e804180760414101
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22784 : Nat.count occurs 22784 = 19078 :=
  @extend_checked_chunks 22720 22784 19015 63 19078 words22720
    count22720 rfl rfl (by decide +kernel)

private def words22784 : List ℕ := [
  0x13801cd137c00904c403504c00ff1a2454600a05dc1cd49a2042c2af042826a0ec42ae13d4a7405101d91244e0c0d4c03502f4035021c21d00e08513e44b113aec40d026c40d0cd013c0cd02de02046a203605360360e7c035c03a0804691079474f079445e079045e1fdc45d0260362
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22848 : Nat.count occurs 22848 = 19142 :=
  @extend_checked_chunks 22784 22848 19078 64 19142 words22784
    count22784 rfl rfl (by decide +kernel)

private def words22848 : List ℕ := [
  0x32c24008842541b9c7220e4ca2c0e4c3b409cc00a09cc21310e83561d4c39f014c2b50a6c6c8050c49805080c7050839205040620394b7203902050dd0ad005f4036182495f02840ac011826f01182513e6c26e0ff026e1f98bc11d041a0017c780037836d044036d089c0480898047
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22912 : Nat.count occurs 22912 = 19206 :=
  @extend_checked_chunks 22848 22912 19142 64 19206 words22848
    count22848 rfl rfl (by decide +kernel)

private def words22912 : List ℕ := [
  0xc500710c500710c4c0700c4c0700c4806f015800a107400a1070d9505ac8c7103cbc508882940a1c1cc004c548178459d123404f035404f00c064a122cd7c11dc374055c9000c31044105456106a85d906a85d80d88156104c30d001430d241c3ea24d43e91c0c3860b910040794869
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count22976 : Nat.count occurs 22976 = 19270 :=
  @extend_checked_chunks 22912 22976 19206 64 19270 words22912
    count22912 rfl rfl (by decide +kernel)

private def words22976 : List ℕ := [
  0x127426606f80b807801ac03a47f73580774357c7731b587730afc2eb0afc2ea1ecc2611ec82612d1c26003a01bf02b41be02b43d202b03d202ac0fc1aa06dd1a9c4e74a5041001b05541f8023605a41e405a575a05a03a501982b52a3083c00d858a03b469205e85122fc4daa00f4930
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23040 : Nat.count occurs 23040 = 19334 :=
  @extend_checked_chunks 22976 23040 19270 64 19334 words22976
    count22976 rfl rfl (by decide +kernel)

private def words23040 : List ℕ := [
  0x62c4b0005888f005441d00008d10298c4402959bd27903c40acc8c9251c22a04b890b04b843d19c099200bc1f500bc68607743e606c0f2a2cf4b3606ec89e029889d029889d029452600488af0290605309c6821c0c9c8165066e0e380d50c00053006c10405c81032a70419086c3af
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23104 : Nat.count occurs 23104 = 19397 :=
  @extend_checked_chunks 23040 23104 19334 63 19397 words23040
    count23040 rfl rfl (by decide +kernel)

private def words23104 : List ℕ := [
  0x11f013a0dec21d0dec2620a203a20a206c11a5d5f21a281801a2800414680031c2c003094c2741830274046c149046c16500300d810b837f04e43b01b7010400402fc0bb05360bac53510c03c207b45542be803b028855317b05522f7498612141d619901d606c021b069c21a062c4b0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23168 : Nat.count occurs 23168 = 19461 :=
  @extend_checked_chunks 23104 23168 19397 64 19461 words23104
    count23104 rfl rfl (by decide +kernel)

private def words23168 : List ℕ := [
  0x3e802004e81ae088c4b105605650cf458b0cf42450764e70076411f0f0011f097011e0970c47074c1b9074c895074889401680f8032c0f8042044b064464714dc3f119e83ac19e82ec19e4109139c108020c1081904dad266865032d823d279015804c005e2c9c05e34b805d0adc39e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23232 : Nat.count occurs 23232 = 19525 :=
  @extend_checked_chunks 23168 23232 19461 64 19525 words23168
    count23168 rfl rfl (by decide +kernel)

private def words23232 : List ℕ := [
  0x25a41a6258c6031eb460202ec587191cd7d05e851005e8966009496605e454a0a84964020404023b4394198c3941988393375439302dc67902d820a0c1c408239440720a440712dc0dd0000819616c3b42e5086a0ff828108ad3c806944e9029015304d0153063002203ec02203ec021
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23296 : Nat.count occurs 23296 = 19588 :=
  @extend_checked_chunks 23232 23296 19525 63 19588 words23232
    count23232 rfl rfl (by decide +kernel)

private def words23296 : List ℕ := [
  0x17d063017c41f2c7430e39a824f091c30d1cb453201b4a5c03dc4051cac1171170117116c1160a2035f0e481bb1e08a740ab8a74051cdf7051c1f90ab04b80ab01370aad36d01c89a85a340c50a3852b0a3459200100f720380c84d94029491c1a91ac01a90ab41a80a2c1a80a281a7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23360 : Nat.count occurs 23360 = 19652 :=
  @extend_checked_chunks 23296 23360 19588 64 19652 words23296
    count23296 rfl rfl (by decide +kernel)

private def words23360 : List ℕ := [
  0x33816a37501f81720404171c04a14942403c28308057cc18110ce5a2a483964d509980a10444203803c152403c11900ca119023b118c00811885b6095015f04ac5b5103019702e802d0260138034417e1178b871854523044852312404a81ae80fc0f883530184d640180eb901805bd
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23424 : Nat.count occurs 23424 = 19716 :=
  @extend_checked_chunks 23360 23424 19652 64 19716 words23360
    count23360 rfl rfl (by decide +kernel)

private def words23424 : List ℕ := [
  0xa34545045cf1610645ef185419109d0e4609a816f03381c302544aa04ad3f1110c3ca1108fb4110803c0430c7905a826e0c6c1ad0c6829b054c0b104f47f333d034412e07f2088005e064405e013405d013405c0c8c56100bc21c00bc36604e03170340365033c365033d069033816b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23488 : Nat.count occurs 23488 = 19780 :=
  @extend_checked_chunks 23424 23488 19716 64 19780 words23424
    count23424 rfl rfl (by decide +kernel)

private def words23488 : List ℕ := [
  0x1583bc385c70d160470d369c2834210188011824806d017106f424706f024618e40ff01d82af03ec2af0b182ae0b1866d0b143c32074344041063f093430043543cf04a41d00b201990b1c199049019819041b919841b919801b824881b81d3c1b700c454800c006302600630dcc062
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23552 : Nat.count occurs 23552 = 19844 :=
  @extend_checked_chunks 23488 23552 19780 64 19844 words23488
    count23488 rfl rfl (by decide +kernel)

private def words23552 : List ℕ := [
  0x2be08312bdc18c1b0883004304841fcc41f096044121d800821d492b08508a108508a10da419b197c742052c2d205282d208202d111d42d169d433e3f80b7600ac1b507581b532a00c732788ad07e832e07e820107e432d07e14e9293482f03d409c055c09b18849c418841f80bbc942
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23616 : Nat.count occurs 23616 = 19908 :=
  @extend_checked_chunks 23552 23616 19844 64 19908 words23552
    count23552 rfl rfl (by decide +kernel)

private def words23616 : List ℕ := [
  0x178032a17803291664f40166457d04c0f71050429d0b290c00b2435d10280fa0f400fa07900f903580f908c42660404138338c13731d00c211602630150263159c4b709a829d091829c00b80073b281d805841d813ec1d70c2403c09a80cc1e2838f33800eb20e41dc15241f91524832
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23680 : Nat.count occurs 23680 = 19972 :=
  @extend_checked_chunks 23616 23680 19908 64 19972 words23616
    count23616 rfl rfl (by decide +kernel)

private def words23680 : List ℕ := [
  0x17808602083ae02083ae02053b402009ec11b8256162c550162c93e0c484ce0854454065009e064c09e025006323fc1dd093001105183e2051819805143950514613051068a050cc3c07782af07781e107745eb010011a1588119072c02d044c02d052c81834c07d51b987d50db81b9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23744 : Nat.count occurs 23744 = 20036 :=
  @extend_checked_chunks 23680 23744 19972 64 20036 words23680
    count23680 rfl rfl (by decide +kernel)

private def words23744 : List ℕ := [
  0x6c810705a059025005a60cb00dd0cac0070db80dc2b302532e502522e4c251088c4c104e41632de84c0189019823ac1981c241971c249941c208be1c1c7aa1c1c7a90848a9429dd334363c12514a02410a000da4338d2824788ce08d00752f404c62db5381058c44f0f203511910087
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23808 : Nat.count occurs 23808 = 20100 :=
  @extend_checked_chunks 23744 23808 20036 64 20100 words23744
    count23744 rfl rfl (by decide +kernel)

private def words23808 : List ℕ := [
  0xc205100c2028d0c1c83306588321160fa303b460f03b02eb4ecc2eb06b411e29e854f08f83c60cd01a90de01a90f240e80f240e70f201660848197113c34d1e0049105f051e075c51d0cb8a990cb47a31e1c4f718584f722042710e8002a27dc02a2f500e313149fc0adc1080ad8108
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23872 : Nat.count occurs 23872 = 20164 :=
  @extend_checked_chunks 23808 23872 20100 64 20164 words23808
    count23808 rfl rfl (by decide +kernel)

private def words23872 : List ℕ := [
  0x12b44040c0c3f312ac7130e140a70e140440e105cd11f8419090041804145020b78cb00a4c07a003828a2ce454206e810006e49a706e459e06e059e119859d072c6650a9c67a0478d53596c00d1b0cb661f182613764a1111dc28011d81a61da01a6060c1a521f81a50e481a402e41a3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count23936 : Nat.count occurs 23936 = 20228 :=
  @extend_checked_chunks 23872 23936 20164 64 20228 words23872
    count23872 rfl rfl (by decide +kernel)

private def words23936 : List ℕ := [
  0x1a48410358cb40358896136802905c00280160028011c02707d82b32e588fa15788f909848f916ac8f814d03a40d2c2b30d2c3a3162c901005c1220bf81210bf485c078c24707881a40ef899c0ef48aa0a300b503543f2035429602ac9db034cd6b12bcd6b036097412b83d107bc289
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24000 : Nat.count occurs 24000 = 20292 :=
  @extend_checked_chunks 23936 24000 20228 64 20292 words23936
    count23936 rfl rfl (by decide +kernel)

private def words24000 : List ℕ := [
  0x315c00b29dc00b0a346a80a3467b0fdd53809cc53c09cc0ab09c80aa00f8405026840402685db0264778150c00415089b6150442400a03b30c4ca5a0ca0a5a36100170df46bd01d86bc08b484809a82290524229016025d0520122051c10e0cc42dd0cc44f4039499616809960454842
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24064 : Nat.count occurs 24064 = 20356 :=
  @extend_checked_chunks 24000 24064 20292 64 20356 words24000
    count24000 rfl rfl (by decide +kernel)

private def words24064 : List ℕ := [
  0x10546b30d646361c2401e0c504bf03b8acd29380f610a035e138c35e13f435d01f035c01ec22f158428a15fc46202d004e0d2491f2be80d854e40d80570044187c0d70b480d60b440d50950236054c430054cc27054850e054893605442980e0404c1cec85317087ef17040f615482e1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24128 : Nat.count occurs 24128 = 20420 :=
  @extend_checked_chunks 24064 24128 20356 64 20420 words24064
    count24064 rfl rfl (by decide +kernel)

private def words24128 : List ℕ := [
  0x17c405904dccbd0870aba23810230aa8d6e04f8522016458c18447eb00ec4f306604e63b4021c1bd01cb0c187e804244e100144e102844e00284c4d02802ef066041e066036a065c289065c68a1b780fc18b4394073c79e014924408041e911386770b7818809f094809f09c509ec6b3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24192 : Nat.count occurs 24192 = 20484 :=
  @extend_checked_chunks 24128 24192 20420 64 20484 words24128
    count24128 rfl rfl (by decide +kernel)

private def words24192 : List ℕ := [
  0x11d06ed199c118199c11800680513e6c050023c522023c25c02380a317800a32bdc0a2113837e100860010900d300b0d7000acbe916f41e316f01240618006064012315ac008046400826c10e70bec0f5145858d05e8342145528806a826e06a844f16642250be42151c1c2fd1c18ab7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24256 : Nat.count occurs 24256 = 20548 :=
  @extend_checked_chunks 24192 24256 20484 64 20548 words24192
    count24192 rfl rfl (by decide +kernel)

private def words24256 : List ℕ := [
  0x1b862101b807e2ab06204fac2f91a342bf0e38a330e345cd1510120151046d0a80d4e0a7c27503a02340ffc23407b4273105cc3e030038e0f3823f26c010442f021f0ac8b9d0ac952e048410824dc85e01f45e608bc00e012800e27a8c6313844251b281a40bd434c0bd53e60bd077f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24320 : Nat.count occurs 24320 = 20612 :=
  @extend_checked_chunks 24256 24320 20548 64 20612 words24256
    count24256 rfl rfl (by decide +kernel)

private def words24320 : List ℕ := [
  0x8867a005065b376043c15e43e2051810e03ac10e0360b7f0124260284c250284c24f24c4466075c0b511580b50cd496c034c3be11500fa0b4c1540b4c8070b488060aec268246020500d81cc00d843d00d485305cc09810740980f1c1d8004802a14102ac228442601bc35101bc215
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24384 : Nat.count occurs 24384 = 20676 :=
  @extend_checked_chunks 24320 24384 20612 64 20676 words24320
    count24320 rfl rfl (by decide +kernel)

private def words24384 : List ℕ := [
  0x9dc02700681f50bdc501000050001c401b00480a500445b60784fb20050983005062736f8627198cb2f12dc00005bc3510dd80780dd80ce0dd43be0dd02ff085c22602f415400445c14eb45c002845c01f4c304000c99c274456c06f856b4f5c56b0fa405f1dd005f268c4aa008c239
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24448 : Nat.count occurs 24448 = 20738 :=
  @extend_checked_chunks 24384 24448 20676 62 20738 words24384
    count24384 rfl rfl (by decide +kernel)

private def words24448 : List ℕ := [
  0x16209ba162002a404802a05400291b20028008805d049c09c012006200f42980e2c9e10e601230e6012306601221e741150dac56c0a583500a5856b230cfac1060181106098519d001b19cc25d0d6825d03882ef0314342129827f024027e02400d2023c0a919789fc34606ac1138118
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24512 : Nat.count occurs 24512 = 20802 :=
  @extend_checked_chunks 24448 24512 20738 64 20802 words24448
    count24448 rfl rfl (by decide +kernel)

private def words24512 : List ℕ := [
  0x232441d3b955c106ac239003062d0030c0811243a2112458b156058b147c301155830108d00e21304116130011607a41a100587e003902ef44682170a302ee0f1405c01c02ed056c1110dac1e415041e320a827020a45ab08e05590714683043883f06e486100481aa00441a912ac1a9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24576 : Nat.count occurs 24576 = 20866 :=
  @extend_checked_chunks 24512 24576 20802 64 20866 words24512
    count24512 rfl rfl (by decide +kernel)

private def words24576 : List ℕ := [
  0x16242082a981ce0ec47ee0ec0e0611fc16400142f0001427200102712f902ee05240510ed80510ed8050060406b060487504e038f0f308741de4ce23044442439ca463af82631cecd540afcdcc1480ae914804e409481a81a7c6580930d76048d068048c0f706d4a5210c851d05b441d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24640 : Nat.count occurs 24640 = 20930 :=
  @extend_checked_chunks 24576 24640 20866 64 20930 words24576
    count24576 rfl rfl (by decide +kernel)

private def words24640 : List ℕ := [
  0x10d005626fc45415bd3a804e403208b002014744f809c80cb1470370012810506e821e1d8806d00f006d018018f0180c0c0e301b9050c6790e1023911083380ed8338262841622846030b101bd0b103d004c413f04c4a3e04c0317085000b05083160508333050424e05001d937c0368
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24704 : Nat.count occurs 24704 = 20994 :=
  @extend_checked_chunks 24640 24704 20930 64 20994 words24640
    count24640 rfl rfl (by decide +kernel)

private def words24704 : List ℕ := [
  0xf202491d7824923cc24823cc2b3046052d10b067e024468c02402d1027068a02702d7026c2d70a783ce0a7808014b40800820024082007e0aec1280cb812712ec390099c390099c62809987261a9c14b24b44a400582fe005870600544d31280775127c0b7127c6e03b0cd610deca37
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24768 : Nat.count occurs 24768 = 21058 :=
  @extend_checked_chunks 24704 24768 20994 64 21058 words24704
    count24704 rfl rfl (by decide +kernel)

private def words24768 : List ℕ := [
  0x251421125106be34c461106948ea06948ea1f4c46002705910a4540b199830e02cc1420dc414127482281b78228028802d01741740170260019125203e483c286c48711e431612f46e6028803412f0a5307143a30714602071091e134002b227462e1a6073b2ea10f114801bc189c1bb
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24832 : Nat.count occurs 24832 = 21122 :=
  @extend_checked_chunks 24768 24832 21058 64 21122 words24768
    count24768 rfl rfl (by decide +kernel)

private def words24832 : List ℕ := [
  0x9b08a3016c753016c81601688fc016450106992a206980af0b48a8c2fb40b2170c2fb1c7c4ed09ec1df1c781df08b435b0bdc0820bdc0820bd80810bd44a80bd49f51458c571975a5d03f4ca303f4c37279cc360390be4039085911485b405fc11438e411320807fb0d9c7fa06d0671
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24896 : Nat.count occurs 24896 = 21186 :=
  @extend_checked_chunks 24832 24896 21122 64 21186 words24832
    count24832 rfl rfl (by decide +kernel)

private def words24896 : List ℕ := [
  0x4a405500fa840b241804d0ffc6a30ffc320333028e039c4655b8c328023c8bb11e41950a1c8dc04940a10ae404a01a829e024c51f024c51f12f0030005ca6d1c088260874454107406410741760ee41760ad8161060c2380ad45930d247bb0ddc40419b0bd315985e601c0925108c657
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count24960 : Nat.count occurs 24960 = 21250 :=
  @extend_checked_chunks 24896 24960 21186 64 21250 words24896
    count24896 rfl rfl (by decide +kernel)

private def words24960 : List ℕ := [
  0x41cad5041d51c044817e015434b01540b10efc0b106e829c06e84191d7012910dc1281d680d908200d9126406b0a043780f1428f1cc818102981810298180029434a029424302900bc028c0bb04a40bb0d40a4112d464904ac56404ac07804a814604a458407d04634a6c24b0278854
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25024 : Nat.count occurs 25024 = 21314 :=
  @extend_checked_chunks 24960 25024 21250 64 21314 words24960
    count24960 rfl rfl (by decide +kernel)

private def words25024 : List ℕ := [
  0x3301550a841c80a802340a802340e143af0e103af0e0c3ae02484b702485fb016c40e1d9458109d45cb030834503083450304344030469807141913c3470b0ba8c8a0ba85910ba43f00ba407111ec86311e80da0f443fb14e815a14e81650dbc58607a06ed07a0145079c00007981d2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25088 : Nat.count occurs 25088 = 21377 :=
  @extend_checked_chunks 25024 25088 21314 63 21377 words25024
    count25024 rfl rfl (by decide +kernel)

private def words25088 : List ℕ := [
  0x26908b20aa422205446731f9009d0ff03312b4897d0e509100db4d2406003d717300e600b00e507c82cd1f68374744c16c49f897029bcbf70db440f45e05260aa052619d43dc02686e00210370297c6df0340826471c91419088fa0a0c03f1f101c912ac1570c7415701301560330077
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25152 : Nat.count occurs 25152 = 21441 :=
  @extend_checked_chunks 25088 25152 21377 64 21441 words25088
    count25088 rfl rfl (by decide +kernel)

private def words25152 : List ℕ := [
  0x12e4a7200c431501b0314078c1430b445090f845081a7c03511500352d382330cb8283046ce420104c480104c4701000e20f74ff235180622d141183d401180adc11710c411617e01e5030414d030414c17d82c908ec2c217d44ee072c8c02f5c6a519c819f19c40a2127c19307b00ab
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25216 : Nat.count occurs 25216 = 21505 :=
  @extend_checked_chunks 25152 25216 21441 64 21505 words25152
    count25152 rfl rfl (by decide +kernel)

private def words25216 : List ℕ := [
  0x1fa820e0ff455003b4750120878c005c218128c0e528980e50a2450e221c38b16b4a0904b447e04b454502ac9e20f4858c02b40e0134c17c062400812cc0081a1c0071a1c26b06b01560b342590b3028016c00a303cc0a303cc2c21bdc1623a095200a7c0c40da44d6028c4d508202ff
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25280 : Nat.count occurs 25280 = 21569 :=
  @extend_checked_chunks 25216 25280 21505 64 21569 words25216
    count25216 rfl rfl (by decide +kernel)

private def words25280 : List ℕ := [
  0x18343601f2c6de1f5872d03e497703e40d403080d406b83ca06cc357158808303c409c0eac09c09d81d40170322051c0171d440164598fef17202d4282849c0c6073d1a385651a3873c0c44b5418f00f805c93f405c49420d800680bc43760bc437104fc15920fc32c0b5c32b013c15e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25344 : Nat.count occurs 25344 = 21633 :=
  @extend_checked_chunks 25280 25344 21569 64 21633 words25280
    count25280 rfl rfl (by decide +kernel)

private def words25344 : List ℕ := [
  0x18200b6041c010128445c12851d402907af0f14cce27142390f3011a0e7c23823d0725220cafe2a88710081c93a1ea03360b7420303a820322782022fa0b7a28f0a0203301340dec4ce253034c081434c007c083007858b0000666098405b1ef02fb1f385a01f3459f02a8a1502a4555
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25408 : Nat.count occurs 25408 = 21696 :=
  @extend_checked_chunks 25344 25408 21633 63 21696 words25344
    count25344 rfl rfl (by decide +kernel)

private def words25408 : List ℕ := [
  0xcd4375072437507209480720cc5071c0e719740e70ed40e612d00760a8020927397dd03a0abc0b980b83a5815c090842209e49c609e020a01ac24303e03ba03dc2c303dc3b906b83b80df49fe0df45ed0af0b15028ccca028c62b0708191070813c07045e131f0060190455117ac0b7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25472 : Nat.count occurs 25472 = 21760 :=
  @extend_checked_chunks 25408 25472 21696 64 21760 words25408
    count25408 rfl rfl (by decide +kernel)

private def words25472 : List ℕ := [
  0x1540230c8c023029408e11740d511840761c3005b0368c79014c6f71ee447e11200a200cc0b717b01a01be01a0023c2720278271259074a297c74a037c17b037801e037817a037417907a417910c0178176c17800f818009e017f1cb82d7228018414941b22b0c533107c99205dc03a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25536 : Nat.count occurs 25536 = 21824 :=
  @extend_checked_chunks 25472 25536 21760 64 21824 words25472
    count25472 rfl rfl (by decide +kernel)

private def words25536 : List ℕ := [
  0xa0c1c50a0870f0d344fa012c4df25346711284057128005612800d5127c281101428039681320c4808022e83893cfc03f2b6caf017404db232c0e6232c2a1101c2a001c429801c45280ca80270ca40271668b7509843f856505dc01d81a612bc1a612b801908ac4d20368304188c23c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25600 : Nat.count occurs 25600 = 21888 :=
  @extend_checked_chunks 25536 25600 21824 64 21888 words25536
    count25536 rfl rfl (by decide +kernel)

private def words25600 : List ℕ := [
  0x106ceb822fc10122fc24f22f90ab034064103400c6033c003059c0030598297059402f04b81c30d1ca040e447ed0498cf703281f611281f611241f5115c7691fc8228145c26e00c826d08683e506b43e4017c46a02847450814b8202b8b810df0ef20df05190dec58c0d301c61e94061
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25664 : Nat.count occurs 25664 = 21952 :=
  @extend_checked_chunks 25600 25664 21888 64 21952 words25600
    count25600 rfl rfl (by decide +kernel)

private def words25664 : List ℕ := [
  0x1b458001b17960f9013200b077400b049428f40ea20e40e9006c0af0068030006830d28e8e1a06dce95157c2b901182b908e00e80c0c040068003f172c64f14d4bff0c10bff24c408116580801c20053212c053235062b13786f226e01d2270c1d5270818510445741044e881040ee3
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25728 : Nat.count occurs 25728 = 22016 :=
  @extend_checked_chunks 25664 25728 21952 64 22016 words25664
    count25664 rfl rfl (by decide +kernel)

private def words25728 : List ℕ := [
  0xa78197048419604841652abc164119c16420e860305500b101b86f104086f006449030644304061c954063c95406dc95306dc4ce0e1003712100360fe83b60fe42f50690061301c1cf407025a15943ab062c3aa0dd86dd094cb6709803af0e1c3af087c02900840c900840c80080220
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25792 : Nat.count occurs 25792 = 22080 :=
  @extend_checked_chunks 25728 25792 22016 64 22080 words25728
    count25728 rfl rfl (by decide +kernel)

private def words25792 : List ℕ := [
  0x338439033824b03343e11c481bc09cc1bc03b01e309c864810300ee102c2da1ad015012cc26b4aa0c6f03a499f35fc60f0b081930b041982bdc0042bdc0e512a405109b40e404301790430179031817801d805d03145c503145c503100240d180ad1e943c61e941201e9019840d4198
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25856 : Nat.count occurs 25856 = 22144 :=
  @extend_checked_chunks 25792 25856 22080 64 22144 words25792
    count25792 rfl rfl (by decide +kernel)

private def words25856 : List ℕ := [
  0x2a829e04ac0fb1cc80fa0c209b01cc09a51ff855810fc9a4270c55b1bd03550c6c35405285a805280001b203cd31d8178062c20e095cc46095c14b12ec0810b8c0582634080354407f1879018419c16a050c64d16dc151230052d0ed40aa04a41dc11381db03401da034006b033c06b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25920 : Nat.count occurs 25920 = 22207 :=
  @extend_checked_chunks 25856 25920 22144 63 22207 words25856
    count25856 rfl rfl (by decide +kernel)

private def words25920 : List ℕ := [
  0xe08fc20fd06b50fcd51c0fcc7c22798c0a00b085e00b059301b836f368408b028018202801810a0415b0a0434b0a0073f015c4a0009812e009834108d013008d01a506f01a506f01a401b81a43e1c8154b8c3fb27101580b343310974047223806e16a806e16a806d296006d185cf92
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count25984 : Nat.count occurs 25984 = 22271 :=
  @extend_checked_chunks 25920 25984 22207 64 22271 words25920
    count25920 rfl rfl (by decide +kernel)

private def words25984 : List ℕ := [
  0x12039d012017c034855405e032c05e057007104ac017832f064032e063c55f283c49400d849401a0b0c05dc37b0d5c2da0d582ec13b83422f68f3503b08c52eec09c034409c034009b5ce4f363e6909f079c154079821e0b6807112a81f212a80da0c9c4510c9c3cb15983cb159850a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26048 : Nat.count occurs 26048 = 22335 :=
  @extend_checked_chunks 25984 26048 22271 64 22335 words25984
    count25984 rfl rfl (by decide +kernel)

private def words26048 : List ℕ := [
  0x3ac009c4c1009b0e743fd0cc02480be894f0be80850be46a807ccc5504601812d741ce25bc1830cdc18303ec47b03ec07503e832b180000412102ae108c5c21da034122c467d00a85e905cc5e830a46a446506a4316001e03b40f82cec7b0068447b068477f0b5c0d0000054f1b6c39d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26112 : Nat.count occurs 26112 = 22398 :=
  @extend_checked_chunks 26048 26112 22335 63 22398 words26048
    count26048 rfl rfl (by decide +kernel)

private def words26112 : List ℕ := [
  0x14a0188094879207040c80f0817c0f044150f043310f301d8068c37e1a14278061036b0e0c0b82cc065e459801f014c888014802b13e809a13e409a1820397181c13e06f81c509700ae1e880ae14c8a721bb40740aa03a00aa0734006c04703584b606e818106e4be70a94913085c09c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26176 : Nat.count occurs 26176 = 22462 :=
  @extend_checked_chunks 26112 26176 22398 64 22462 words26112
    count26112 rfl rfl (by decide +kernel)

private def words26176 : List ℕ := [
  0xa683de077c168077c1fd05c009407740942354093135c09311b821e05d467a10b83e408801b7003864d00380a90d7479c0d70bda0cf8bd921d40421c60d03197809307c412a1aa8806091c28b0fd411a04101710410170208c1701c501130bd00bd1b2416e14a416d14a46900774188
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26240 : Nat.count occurs 26240 = 22526 :=
  @extend_checked_chunks 26176 26240 22462 64 22526 words26176
    count26176 rfl rfl (by decide +kernel)

private def words26240 : List ℕ := [
  0xbc35e00b800d00cca2600a01c5029437f0700de807004272654546001802800140283c541fc073827e06c021516700640b4418c055018b03b871b0b3c5f408c854201805f301807560a6c10f0a6c1090284108083c1c111e405a0fd402e1d1024b056c15513941550b80e920828638
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26304 : Nat.count occurs 26304 = 22590 :=
  @extend_checked_chunks 26240 26304 22526 64 22590 words26240
    count26240 rfl rfl (by decide +kernel)

private def words26304 : List ℕ := [
  0x68c2de068c054032405414442dd03f4063220406313f408102e84e3017420448f86e501446e408d053a07600ea01940ea075c25f07583e105ec68405e905605e866e05e44910c7849f11140be18680ea2034655201c2c41b481bf15dc1be0c648460c601340d040f00d040f000bc0ef
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26368 : Nat.count occurs 26368 = 22654 :=
  @extend_checked_chunks 26304 26368 22590 64 22654 words26304
    count26304 rfl rfl (by decide +kernel)

private def words26368 : List ℕ := [
  0x110c49c1950a57195024913d846e13d803b268c35e1b2035d1a2835d1a242a808b847b0fac2d20670a572028608016c4001d8c66603ac37b03ac35006b00371a540b71cfc34f1a680af1a64c6d1b183fa0a200040e1805208140591bd03690e284f60204580020420f0a406f01948086
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26432 : Nat.count occurs 26432 = 22718 :=
  @extend_checked_chunks 26368 26432 22654 64 22718 words26368
    count26368 rfl rfl (by decide +kernel)

private def words26432 : List ℕ := [
  0x47402c04701ed046c1ec0f446f30f44bb605381701920170509c16f1f5c14702a03a5029c3a4029d2a01b8845f1e481b81a9569a228c04d1e8c5aa02282720228401022455302242d00220e5e01c402706740bb06700bb1c3013814e44fb06b04fb044c4fa14dc005014030e0efc49c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26496 : Nat.count occurs 26496 = 22782 :=
  @extend_checked_chunks 26432 26496 22718 64 22782 words26432
    count26432 rfl rfl (by decide +kernel)

private def words26496 : List ℕ := [
  0x8cc41f0c908dd07c430804b084a3680181042c1800e781800e7417f023cdae4d0022827184a10fec13b00f82f40944565124863a0a489180560473055c472055c472055847105582780554696200486b34300da0b942f93c884621bb81921540066444c17b054417a015817a04746cf
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26560 : Nat.count occurs 26560 = 22846 :=
  @extend_checked_chunks 26496 26560 22782 64 22846 words26496
    count26496 rfl rfl (by decide +kernel)

private def words26560 : List ℕ := [
  0x3e812607ec1261270443285044211c48012158381217003904044861e4c1980ee124609a42640b80091051412d051431b051031b36ac210078033942f833826088970f154140180116017c3f0017c1510058151034810903441321a6813108202b706d82b706d42b64248ce63b28508
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26624 : Nat.count occurs 26624 = 22910 :=
  @extend_checked_chunks 26560 26624 22846 64 22910 words26560
    count26560 rfl rfl (by decide +kernel)

private def words26624 : List ℕ := [
  0x3c5030510340d30f083044a9c2843b7428317240bb0a542c112482c117942c00b582ac0000a055eb021e055000b0f841d90f841d8058c1d7058835804ac5854f9c8c543f48c409fcc4309f8bf10fac616059416d05904a40bfc0cb0bf838b03703cc0bf400f017400e2a2c14d115414c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26688 : Nat.count occurs 26688 = 22973 :=
  @extend_checked_chunks 26624 26688 22910 63 22973 words26624
    count26624 rfl rfl (by decide +kernel)

private def words26688 : List ℕ := [
  0x1578376081c19a01d00e918480e920c80e81c382660dac4780dac20301506670f2066606746190674287074c28605dc9f405dc07f05d88c91d705c41d7034b1d6c23c1a2c23c382823b21dc1ff02d814403085920664e0e09e4829049068224dc9ff24dd52224d84a502041710704195
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26752 : Nat.count occurs 26752 = 23037 :=
  @extend_checked_chunks 26688 26752 22973 64 23037 words26688
    count26688 rfl rfl (by decide +kernel)

private def words26752 : List ℕ := [
  0x146947d080c0c747e0107247c5c9044c5c81414c8a42b057738843f407f801c130c3f3130c28a112028a102c28910288e20d9404a0f00049102449c10206610b305d5080892d056032134f832134f43200d44318017831f48f85a820700d21ac0e94152013719a00cc15d80cc15d80cb
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26816 : Nat.count occurs 26816 = 23101 :=
  @extend_checked_chunks 26752 26816 23037 64 23101 words26752
    count26752 rfl rfl (by decide +kernel)

private def words26816 : List ℕ := [
  0x14c4292142c2921c202911c1c5a1099465724d4657040c656319c5ad268855b029455b04c80f9044023622fc53743e8bd005700420570011056c1dd05684344e301c411342061690314005031402a0427053c42602e8426003835a03b48a201888a1179c33321c0333216827100581ba
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26880 : Nat.count occurs 26880 = 23165 :=
  @extend_checked_chunks 26816 26880 23101 64 23165 words26816
    count26816 rfl rfl (by decide +kernel)

private def words26880 : List ℕ := [
  0x9940b5093c0ca1810d4c063876c1cfc09006c81010670100065801a0a20b940a2110209e82dd09e42dd0d002dc00e82db00e82db00e422f0084320172414617244df17200412cd00130124445000d43d122c14119281411ca83c302f83c21a046d810106d819fc61e16c416f16ec358
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count26944 : Nat.count occurs 26944 = 23229 :=
  @extend_checked_chunks 26880 26944 23165 64 23229 words26880
    count26880 rfl rfl (by decide +kernel)

private def words26944 : List ℕ := [
  0xba85d00d0407101180710d00480068c2ad08e411d08e40d2239411c00f844c00f80f200f402c0be802c0be802b0be402a16c45ed1fd4cc5076017821189dd005014803d0af303cc38503c923208782d7130124908b8af91b1045c15901ee0d5002a12181ed05b805a073c05940fc22e
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27008 : Nat.count occurs 27008 = 23293 :=
  @extend_checked_chunks 26944 27008 23229 64 23293 words26944
    count26944 rfl rfl (by decide +kernel)

private def words27008 : List ℕ := [
  0x23447906e001106e00840088b0005d019c05cc50505cc2c914a4f2e187c5590bec5580ac026711e832811e45340cb018715c0a632ea46de17502a2310c009021800809701170970116096c0f607c00ed00880ed09900ec0ca40eb00dc1f900dc19600d80bf00d81ef00d459e0bacba4
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27072 : Nat.count occurs 27072 = 23357 :=
  @extend_checked_chunks 27008 27072 23293 64 23357 words27008
    count27008 rfl rfl (by decide +kernel)

private def words27072 : List ℕ := [
  0x7b49702e5c2160634215063425506309b72a1406b029806b168406a1d9008f1d9082909101c70b5004817e01c629a806e152c25b068025a068025a0844ac30c64f13118c426118c90511884452b80384138c38407402f71e242f7068864f23383e501446fb031c42e75ec42e0aacaa9
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27136 : Nat.count occurs 27136 = 23421 :=
  @extend_checked_chunks 27072 27136 23357 64 23421 words27072
    count27072 rfl rfl (by decide +kernel)

private def words27136 : List ℕ := [
  0x16c1f80ad404d0ad404d0ad037204702061b68073141c065200069e143869d10281181380118011816501181651378bbc13780c01374547219c53800fc3ba04583b9011c7531a042ad19140900acc25a02244ce372408136140d311b81800ae053c008825c008425c17244e4002cb64
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27200 : Nat.count occurs 27200 = 23485 :=
  @extend_checked_chunks 27136 27200 23421 64 23485 words27136
    count27136 rfl rfl (by decide +kernel)

private def words27200 : List ℕ := [
  0x644f30ab82e502d04b613ac4b5043cece1f6446b1890d35080c326066852506681c906641070c201060c200a00db4a280398a2809f8ce009f403409f09b621709b5155401225e41321dbc132034c1310b4013002341ed02344c105a44c1125c3ac4e6c37228f80382598848016c848
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27264 : Nat.count occurs 27264 = 23549 :=
  @extend_checked_chunks 27200 27264 23485 64 23549 words27200
    count27200 rfl rfl (by decide +kernel)

private def words27264 : List ℕ := [
  0xa808bb121c20c116820c012420b10ac2296b8037a074c379108cf6b00d507a03387b20df87a6019472b019458b0e7458a0e700a502cc13702cc137334804e0a5429b01e839f13b01a913b01a90ca81a800ec58413a83fa13a451316e40371ac004d01c049a08500f9306842508a430d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27328 : Nat.count occurs 27328 = 23613 :=
  @extend_checked_chunks 27264 27328 23549 64 23613 words27264
    count27264 rfl rfl (by decide +kernel)

private def words27328 : List ℕ := [
  0x33c614043c88105bc1650bc44b10a30ce80e6c1793bc43230db8502038c03a0db41fc041c078073803007344982d0419a01881990d5c2fd0d582b60b7c18c0d5418c050818b009005f0090421008c9c60088bf503ccbf50a181b40df4d30041c09803a809703a809717340960a806eb
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27392 : Nat.count occurs 27392 = 23677 :=
  @extend_checked_chunks 27328 27392 23613 64 23677 words27328
    count27328 rfl rfl (by decide +kernel)

private def words27392 : List ℕ := [
  0x2730660034c9260348cc81050a46104cabc19702d411102d3111042d08cc04c110c52405f12480a600470e1c046016842f0fc05c1019079301a879301a83740f340780f3407819a8122162c2f8115406016280601b580cc24341cb2cec1ca3d50617055861705582bd05542bd1118088
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27456 : Nat.count occurs 27456 = 23741 :=
  @extend_checked_chunks 27392 27456 23677 64 23741 words27392
    count27392 rfl rfl (by decide +kernel)

private def words27456 : List ℕ := [
  0x62c22506280c708cc5c9007425606a82560384583233c582196c58102f45811aec58006b4013222415a0c8c15a01bc1590c88212199c0382b2044803943190a5407808bc07707fc5440a5062203f432520e076f02281ae070418e0da018e0d9c18d04d427328f018500742710070e4d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27520 : Nat.count occurs 27520 = 23805 :=
  @extend_checked_chunks 27456 27520 23741 64 23805 words27456
    count27456 rfl rfl (by decide +kernel)

private def words27520 : List ℕ := [
  0x17a839a00d405410c429b2a7809843383533b781a306e468a1ab868a1ab848a0c10142070c14205441a40c0c08d0c0814c032063c031c35f06c835e0b201f503d81f4180806901dc0690794068112c563079cb48079c48e07985da0e8cff70b586c30ca06c20ca07d70c9c3693db02ae
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27584 : Nat.count occurs 27584 = 23869 :=
  @extend_checked_chunks 27520 27584 23805 64 23869 words27520
    count27520 rfl rfl (by decide +kernel)

private def words27584 : List ℕ := [
  0x4dc3da04dc3da04d82730094dd51d501e01a141e022f41bc22f01de1b406de05dc0c42b98a7d09aca7c05b449e172832809fc26509fc28e17203263d7032a10f809304b8bfa10cc04706fc3330024cf5036c4d903684bc022411902245e702205e602205501a6c19a2d7419a0c20232
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27648 : Nat.count occurs 27648 = 23933 :=
  @extend_checked_chunks 27584 27648 23869 64 23933 words27584
    count27584 rfl rfl (by decide +kernel)

private def words27648 : List ℕ := [
  0x2ac68602a89fc02a8fcf02a4017243425f062825e05b4ea305b01d005b01ff02e04620528477052874a170852207302df33b41260d644ec0d6087b0df087b0df013e0dec19e015819d139c19d139803d13987531394361049c3610d043252f6448209b470609cc89a031489a049c52d
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27712 : Nat.count occurs 27712 = 23997 :=
  @extend_checked_chunks 27648 27712 23933 64 23997 words27648
    count27648 rfl rfl (by decide +kernel)

private def words27712 : List ℕ := [
  0x7b09650ab429b0ab4bc10cd866012a000c12a000c076800b05d800a0ed000a0de000913100080c281ce003421a003418e00302190f68bfa0528085123cf690e403630e3c00d056c03e05b01e305ac42b179c08f0b140300b100300b105c92e905c90b2c6db07d82ff02b04cb02b03b0
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27776 : Nat.count occurs 27776 = 24061 :=
  @extend_checked_chunks 27712 27776 23997 64 24061 words27712
    count27712 rfl rfl (by decide +kernel)

private def words27776 : List ℕ := [
  0x1c080f3088c0f30754825075451907506ea2b400f722ec3081e6c307007c6f603fc0e500149db14d41b247e852716f0674048c08c074008c074020f196c0ae10b8fdf052009313b400d163000c26b000c157c710008042501a902f15384e30ad42cf0ad00d80ad00d80acc1bd14000bc
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27840 : Nat.count occurs 27840 = 24125 :=
  @extend_checked_chunks 27776 27840 24061 64 24125 words27776
    count27776 rfl rfl (by decide +kernel)

private def words27840 : List ℕ := [
  0x26c19403a819314c426d07e82b207e47d907e45f31304245152c24515282442ed88bb2ed80890f380881b203a1194c121194c01e023426502307f11c981a703041a70348710034845300142a503409b60340047033c5590a0825603b42560a043b81bf8107005c4b50c844b40c8051f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27904 : Nat.count occurs 27904 = 24189 :=
  @extend_checked_chunks 27840 27904 24125 64 24189 words27840
    count27840 rfl rfl (by decide +kernel)

private def words27904 : List ℕ := [
  0xad4c091508249320c249231899f29704525a9c451092808a59a8092061c09200f80910b642790b643550b60b7d223c15129382c640e470e158844f00243960b0820450b049e0af0160043c4731a1c3a715683494d9c14f0d9821e0e7021d311c4c02e740071e701ac13181ab1a28263
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count27968 : Nat.count occurs 27968 = 24253 :=
  @extend_checked_chunks 27904 27968 24189 64 24253 words27904
    count27904 rfl rfl (by decide +kernel)

private def words27968 : List ℕ := [
  0x6044b613205131fa051319981a5017c1a4224c0962a74096038c095038807f0b588b40b58acb026435232d803c16cc55003681c009ec1c90a5c7c90a582f009b002e250402e178c4440c9000d1134167120438112041d7148c380093478707840f015b4b481b300200a5c0180ad8018
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28032 : Nat.count occurs 28032 = 24317 :=
  @extend_checked_chunks 27968 28032 24253 64 24317 words27968
    count27968 rfl rfl (by decide +kernel)

private def words28032 : List ℕ := [
  0x11b05900e9444d07a858e151401b0e6801b0914e0906d06fa091065c14a015e03441041a5018e10b418d0a604ba1ea87420450a44044ce410ac84c718804b2110834011082cf082014c11040ab0ab4c2105041d25de819d02b019d443819c6530a8c56f4113152827a01542350cd49fb
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28096 : Nat.count occurs 28096 = 24381 :=
  @extend_checked_chunks 28032 28096 24317 64 24381 words28032
    count28032 rfl rfl (by decide +kernel)

private def words28096 : List ℕ := [
  0xe014b25095320ed43cd0d283f601a4003016c00300301b7019c3d6047c2880d303390d303380f9c3373ea866a1be82a115b072f1fd449402b07d013b81f200d042500d01ec00cc10300c84c1052865f166465e055c15e08941f00c0c94a040494a040494917a8048047545e1704590
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28160 : Nat.count occurs 28160 = 24445 :=
  @extend_checked_chunks 28096 28160 24381 64 24445 words28096
    count28096 rfl rfl (by decide +kernel)

private def words28160 : List ℕ := [
  0x4a06f604084c503a48a806888a711242ad1ea82ad05ec2ac05ec2ac05e85c50b7c3af024082e0240ef0023c0b5070442907040aa0700398070024706fc24706f80ff06f88b02bfc6d611d412800ecd7400e875700e8b9e00e4c8f2500d451698d172b2459000443af00403af1c5414c
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28224 : Nat.count occurs 28224 = 24509 :=
  @extend_checked_chunks 28160 28224 24445 64 24509 words28160
    count28160 rfl rfl (by decide +kernel)

private def words28224 : List ℕ := [
  0xbc404a0bc01320bbc93e117410611d073a01983c30acc3c32f7828f03601f8015c050015847f0f9c08707540c8084010f146009c1e440560c24e2b08192452ef063f126463f126410e0350332034c89801b41c109dc1c11a741c016d408c16d008b2d10111193c080091c110091c03f
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28288 : Nat.count occurs 28288 = 24573 :=
  @extend_checked_chunks 28224 28288 24509 64 24573 words28224
    count28224 rfl rfl (by decide +kernel)

private def words28288 : List ℕ := [
  0x11280c111280c001982fb18241910a7830202dc10102dc6351754575020819e1e6c953222c01e18487582ecc4062ecd57d1a2db0a024016900781d126f81d125741d012141d0072c2ad4fb82ad4fb8a55012cf8e08d8deb028d33602880610288306028414511403de043c14e0bc4376
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28352 : Nat.count occurs 28352 = 24637 :=
  @extend_checked_chunks 28288 28352 24573 64 24637 words28288
    count28288 rfl rfl (by decide +kernel)

private def words28352 : List ℕ := [
  0x61cc2d034814609ac47c0b900740b900841c0408302885a404e840d0048705094cacb09606400960c3d055c1620918162091520d0a2520c0a201690a2055b020c641020c6410b7843314b52881eb8eef041566f1dd0c85093068309301f7221415d0fd415d132438c132416713200c1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28416 : Nat.count occurs 28416 = 24701 :=
  @extend_checked_chunks 28352 28416 24637 64 24701 words28352
    count28352 rfl rfl (by decide +kernel)

private def words28416 : List ℕ := [
  0x95099003602c9094cd10094805d02f42ba4f2c67a383018305384820cc05d70cbc09a318076b1b6c03400fc1b102d411d2ba01b019e40e801980e8098c0e72b880e71de017b13bc794071d4ac1d948702f34d7608a16a2158c7741a9825604d868504d878004d477804d07770ad507a
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28480 : Nat.count occurs 28480 = 24765 :=
  @extend_checked_chunks 28416 28480 24701 64 24765 words28416
    count28416 rfl rfl (by decide +kernel)

private def words28480 : List ℕ := [
  0x2dc4b20de83fa0de519d039809e1b8c8a80d0c1950c4865f0c480c106e441406e4761017010a1004b7d100068611f440511f00e81ea8afc01f0aad046408d26402b906dc4fb06dc4fa06d802106d493d06d4bf30a88bf30784bc6078042715cc75e02bcc0c42a422b07480bd28bc0bc
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28544 : Nat.count occurs 28544 = 24829 :=
  @extend_checked_chunks 28480 28544 24765 64 24829 words28480
    count28480 rfl rfl (by decide +kernel)

private def words28544 : List ℕ := [
  0x108829b2c88b580fac4940cf44940cf0493201406f20140e10904634090495e1bf84a827282ee0aac2ee0aa82ed21f01212c4012113a812009643970ae0397005c1600adc15f1bf01ce137c41e076041d076041d18f841c10b855c10b41443b181c80aec1c80c6417c0a681a3095c1a2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28608 : Nat.count occurs 28608 = 24893 :=
  @extend_checked_chunks 28544 28608 24829 64 24893 words28544
    count28544 rfl rfl (by decide +kernel)

private def words28608 : List ℕ := [
  0x4910a9e06346910fd80322ff40322ff433104604071a1c1282d2c79c1ef008001d035318d80b618d435218d03ca01f03ca048c3c9066816a06e8b38012001403cc33c03a07e4039c56d01bcb310028db705a5034005c0b72e3c113008c1210e00572014c48d01480714f000710454b78
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28672 : Nat.count occurs 28672 = 24957 :=
  @extend_checked_chunks 28608 28672 24893 64 24957 words28608
    count28608 rfl rfl (by decide +kernel)

private def words28672 : List ℕ := [
  0x4cc9aa02d859b1b641831ce452e332852e0b9026a0a2826930fc03c010c03c12c001c0e5046a0f8001f1ab83152554289023c07110fc7b910f87b9037c83f0378223131837f08cc37f13100d71bc80d61b5409901281870ad432c0d544960c804961d0044b34ecc9d0ff81ad00c02e1
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28736 : Nat.count occurs 28736 = 25021 :=
  @extend_checked_chunks 28672 28736 24957 64 25021 words28672
    count28672 rfl rfl (by decide +kernel)

private def words28736 : List ℕ := [
  0xb741ff1eb02d41a6c2d41eac1ce2cf8575176c25e165401701c847401c4b16063caff0638bd9007c262046013713f41330a90260035812d0358022051c681051c1d8257c1d805a004a059c15e0aa021904084d80e884d70e8459c0e803b3031c3b31a9c3b209f400d1a988b834488b7
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28800 : Nat.count occurs 28800 = 25085 :=
  @extend_checked_chunks 28736 28800 25021 64 25085 words28736
    count28736 rfl rfl (by decide +kernel)

private def words28800 : List ℕ := [
  0x5f82e105402e019a42df03ec32903ec3290e508300a2c59207343090460308028c5cc0e681ef3c242c51d286300be006d162806d03101c204b81ac04b453507fc53407fc53407f94720d5c61b0d5c8e6087449007d8b69154461c056419d05642c52a68437064443657f42070b74980
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28864 : Nat.count occurs 28864 = 25149 :=
  @extend_checked_chunks 28800 28864 25085 64 25149 words28800
    count28800 rfl rfl (by decide +kernel)

private def words28864 : List ℕ := [
  0x780e4408c096608bc0f50c3816e09380d7029c5cf029c11211b02b1034c2b00f382b00ea00250b1c286076c286076c01904c428404c40f403e00f30b3c7bc0b380e2083882e08382d6174cb5d130c7c1008c92a233845101a46ca18b878903e02ca17342ca0b681390b684052594280
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28928 : Nat.count occurs 28928 = 25213 :=
  @extend_checked_chunks 28864 28928 25149 64 25213 words28864
    count28864 rfl rfl (by decide +kernel)

private def words28928 : List ℕ := [
  0x328114040011307bc2110ea0211007c0a3007c0a20d903eb070c35a070866802a410907046670278a6f027828f027450302707f81218561169c65404c465304a021509243ed07f43ae0e288132f6c5d4057820b39dc0261ef020a47d8209131c52a0c28537043c537143c61808c4428
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count28992 : Nat.count occurs 28992 = 25277 :=
  @extend_checked_chunks 28928 28992 25213 64 25277 words28928
    count28928 rfl rfl (by decide +kernel)

private def words28992 : List ℕ := [
  0x3350c61258c8ac0b4c83d0c9c24c0c9c0440cb404359401b710f413c1810557022c5c2022c29b022829a00ac2ce108c29215dc9cb15dcb240cd0408199476606548cd17f4137139817802f41782c8808500a0252009c03016186070f7403c174473b17404360be43e630243150328043
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29056 : Nat.count occurs 29056 = 25341 :=
  @extend_checked_chunks 28992 29056 25277 64 25341 words28992
    count28992 rfl rfl (by decide +kernel)

private def words29056 : List ℕ := [
  0x22d43e90dc000d094814707180cc0714367057050f005403c04a41bd04a4ddd04a01e9065873f0ae02970adc297276829609680a2007494200708cc144c2331b9c591033c1004b7c10001a80ff33a40ff33940fe06dc0fd14d40ec15340eb011405f1db805f1dd005e10d005d0f98c62
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29120 : Nat.count occurs 29120 = 25405 :=
  @extend_checked_chunks 29056 29120 25341 64 25405 words29056
    count29056 rfl rfl (by decide +kernel)

private def words29120 : List ℕ := [
  0x9cdca0098577011837219b437800acfdb0d4cbfa0cd0ca50924a82158ce295a5c149313837f0dd41530dd415217280c11b040c120dc13d2a7c13d09c813c06d013c06cc42006cce332a58177013c0a4013c290013802a2b309320e840ef12b858c22f896d482003b0274e0a18d4d39
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29184 : Nat.count occurs 29184 = 25469 :=
  @extend_checked_chunks 29120 29184 25405 64 25469 words29120
    count29120 rfl rfl (by decide +kernel)

private def words29184 : List ℕ := [
  0x306cb03702fc03a45f31c9409801b44390b5855e069c3242ddc79100c4790012c78f01296b71ac8426181c0f901ec6930e8869324f810f073c25f2d7425e02789d80a9c9d7144010614400ad04840ad048478a3aa01111b9411111ac20000501ff1d1889f01a0b2e09b0158011c074
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29248 : Nat.count occurs 29248 = 25533 :=
  @extend_checked_chunks 29184 29248 25469 64 25533 words29184
    count29184 rfl rfl (by decide +kernel)

private def words29248 : List ℕ := [
  0x40455f040024703fc24703fc9141d04e8030302141c4807d0b1c07d1224647008c2ae02b03fc05006a4127c6a4127c11301341eb06b1c372ac41870e74040390429704482970fd43f90fd084d0fcc18e04b402a33f002a0e4002902600280260976025c4390d9807a190807a03d0032
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29312 : Nat.count occurs 29312 = 25597 :=
  @extend_checked_chunks 29248 29312 25533 64 25597 words29248
    count29248 rfl rfl (by decide +kernel)

private def words29312 : List ℕ := [
  0x26cc3250da032422dc3232bf0066020c066020c490020845f00ac10500442291b242530cd870a26d470a2a3870928b41200de84210f444210f4031f17c49e017c079e1f348552c489c2284c4ca09384ca203015920080440abc2870f24a15110c3e8344d5f911345c518dcccb040403b
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29376 : Nat.count occurs 29376 = 25661 :=
  @extend_checked_chunks 29312 29376 25597 64 25661 words29312
    count29312 rfl rfl (by decide +kernel)

private def words29376 : List ℕ := [
  0x16b42be11084e5148c05202c92872d7c1ca0e480373e8826e139004503883ab002c3f929a415d04d8b4a04d42c50a6c6941a4006202b80540f741c415e852120f819d001019d000c19c1f0cd402a580840d741790d741240d7018e048065900bc2e70b601b90f6c07a0f6c4102010325
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29440 : Nat.count occurs 29440 = 25725 :=
  @extend_checked_chunks 29376 29440 25661 64 25725 words29376
    count29376 rfl rfl (by decide +kernel)

private def words29440 : List ℕ := [
  0x1c1038913b038911304c104444c008d813308d41db040c17f08d01de14acb161ddcb1505b01ec08546e400946ab0fc04f30fc01930fbc6072a401fa1f501f9207c29c090029c103c29b483c2e51fe00ab1fe07ad05c07361664667166419f057419f16940ef16900a6168c02d16b4836
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29504 : Nat.count occurs 29504 = 25789 :=
  @extend_checked_chunks 29440 29504 25725 64 25789 words29440
    count29440 rfl rfl (by decide +kernel)

private def words29504 : List ℕ := [
  0x36fc45f166cb7a12dcb7a10784a613c452e25b80750ff807507385c402f077a30e81ac11783eb11e874e11e8405046040511e44046a547b81cc817515001750cb026a2184ae002048c201dc35401d8aaf30e070b0cfc07214692cb43501a9272c0f51d48a5d0c6417b0c6017b0e10169
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29568 : Nat.count occurs 29568 = 25853 :=
  @extend_checked_chunks 29504 29568 25789 64 25853 words29504
    count29504 rfl rfl (by decide +kernel)

private def words29568 : List ℕ := [
  0x3c46ca03c00761578076167015e0af415e103c34d39cc265029026502903aa0adc2520b9c2510b9c6a30b986a2191c6e30b0020a1634461163512409686c709641011eac4e813284e829c49f1079854d0e705621a405620e3c2a60e3c33604e003b05bc6f9044c086044c0e704480e6
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29632 : Nat.count occurs 29632 = 25917 :=
  @extend_checked_chunks 29568 29632 25853 64 25917 words29568
    count29568 rfl rfl (by decide +kernel)

private def words29632 : List ℕ := [
  0xb700a104500a11c140a0004409f05081df05082e51028d591024411102425b106818c106425a3a247c908a425d08a41050ab41050ab41040ab02000aac1d40f841d31f301d318341bb1c3001c06041f006041ef4268184032018416b418362c818305c009e492009d7af8a8b09dc967
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29696 : Nat.count occurs 29696 = 25981 :=
  @extend_checked_chunks 29632 29696 25917 64 25981 words29632
    count29632 rfl rfl (by decide +kernel)

private def words29696 : List ℕ := [
  0x7a009d007471d3d5808e3c180d60e8803362f40d525702d702500e91de03471de0b34079cada079c51f0d7cba30be855d015c1540568153056816307040a50704d0a0700c980700b5c06fd6ad06f81b71c7402511581b6115821a0814397036444535b02530a58449030801b00800a2
]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem count29760 : Nat.count occurs 29760 = 26045 :=
  @extend_checked_chunks 29696 29760 25981 64 26045 words29696
    count29696 rfl rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Exactly 26069 exponents below 29785 have a power of two containing 666. -/
theorem count_before_29785 : Nat.count (fun n : ℕ => [6,6,6] <:+: Nat.digits 10 (2^n)) 29785 = 26069 :=
  @extend_checked_tail 29760 29785 26045 24 26069 25 0x49099e0cf48e511fc6e92034a2315280b40ae461a31bc61907f80bf3128334224833307a459c07a4348
    count29760 rfl rfl (by decide +kernel)


end OEIS.A007356
private theorem transfer_count {p : ℕ → Prop} {a b : DecidablePred p} {n k : ℕ}
    (h : @Nat.count p a n = k) : @Nat.count p b n = k := by
  rw [Subsingleton.elim b a]
  exact h

theorem OMA.solution : OMA.R_oeis_a007356_R1.H1 := by
  unfold OMA.R_oeis_a007356_R1.H1 OMA.S_oeis_a007356.P
  exact transfer_count OEIS.A007356.count_before_29785
