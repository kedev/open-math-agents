import Mathlib

-- A007356 results. Codex with gpt-6.2-astra and gpt-6.2-sol.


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


/-!
# The decimal suffix orbit of powers of two

For every positive width `m`, exponents at least `m` give the same suffix
of `m` decimal digits precisely when they are congruent modulo `4 * 5 ^ (m - 1)`.
-/

namespace OEIS.A007356

/-- The odd-prime lifting-the-exponent formula at the base `2^4 = 16`. -/
theorem padicValNat_two_pow_four_mul_sub_one {j : ℕ} (hj : j ≠ 0) :
    padicValNat 5 (2 ^ (4 * j) - 1) = 1 + padicValNat 5 j := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [pow_mul]
  have hval : padicValNat 5 15 = 1 := by
    have h₁ := (padicValNat_dvd_iff_le (p := 5) (a := 15) (n := 1) (by decide)).mp
      (by decide)
    have h₂ := (padicValNat_dvd_iff_le (p := 5) (a := 15) (n := 2) (by decide)).not.mp
      (by decide)
    omega
  simpa [hval] using
    (padicValNat.pow_sub_pow (p := 5) (x := 16) (y := 1) (by decide : Odd 5)
      (by decide) (by decide) (by decide) hj)

private theorem two_pow_zmod_eq_one_iff (q k : ℕ) :
    (2 : ZMod q) ^ k = 1 ↔ (2 ^ k : ℕ) ≡ 1 [MOD q] := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    ZMod.natCast_eq_natCast_iff (2 ^ k) 1 q

private theorem orderOf_two_zmod_five : orderOf (2 : ZMod 5) = 4 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · decide
  · intro p hp hd
    have hp2 := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two
      (show p ∣ (2 : ℕ) ^ 2 from hd)
    subst p
    decide

private theorem five_pow_dvd_two_pow_four_mul_sub_one_iff {m j : ℕ} (hm : 0 < m) :
    5 ^ m ∣ 2 ^ (4 * j) - 1 ↔ 5 ^ (m - 1) ∣ j := by
  by_cases hj : j = 0
  · simp [hj]
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hpositive : 1 < (2 : ℕ) ^ (4 * j) := one_lt_pow₀ (by decide) (by omega)
  rw [padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hpositive),
    padicValNat_two_pow_four_mul_sub_one hj, padicValNat_dvd_iff_le hj]
  omega

private theorem two_pow_mod_five_pow_eq_one_iff {m k : ℕ} (hm : 0 < m) :
    (2 ^ k : ℕ) ≡ 1 [MOD 5 ^ m] ↔ 4 * 5 ^ (m - 1) ∣ k := by
  have hfour (h : (2 ^ k : ℕ) ≡ 1 [MOD 5 ^ m]) : 4 ∣ k := by
    have hfive : 5 ∣ (5 : ℕ) ^ m := dvd_pow_self _ hm.ne'
    rw [← orderOf_two_zmod_five, orderOf_dvd_iff_pow_eq_one, two_pow_zmod_eq_one_iff]
    exact h.of_dvd hfive
  constructor
  · intro hk
    obtain ⟨j, rfl⟩ := hfour hk
    have hj := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp hk.symm
    exact Nat.mul_dvd_mul_left 4 ((five_pow_dvd_two_pow_four_mul_sub_one_iff hm).mp hj)
  · rintro ⟨j, rfl⟩
    rw [mul_assoc]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mpr
    exact (five_pow_dvd_two_pow_four_mul_sub_one_iff hm).mpr (dvd_mul_right _ _)

/-- The multiplicative order of two modulo each positive power of five. -/
theorem orderOf_two_zmod_five_pow {m : ℕ} (hm : 0 < m) :
    orderOf (2 : ZMod (5 ^ m)) = 4 * 5 ^ (m - 1) := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one <| (two_pow_zmod_eq_one_iff _ _).mpr <|
      (two_pow_mod_five_pow_eq_one_iff hm).mpr dvd_rfl
  · exact (two_pow_mod_five_pow_eq_one_iff hm).mp <| (two_pow_zmod_eq_one_iff _ _).mp <|
      pow_orderOf_eq_one (2 : ZMod (5 ^ m))

private theorem coprime_two_pow_five_pow (a b : ℕ) : (2 ^ a).Coprime (5 ^ b) :=
  ((show Nat.Coprime 2 5 by decide).pow_left a).pow_right b

/-- Two powers with exponents at least the suffix width have the same decimal suffix
exactly when their exponents are congruent modulo the stated period. -/
theorem two_pow_mod_ten_pow_iff {m a b : ℕ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    (2 ^ a : ℕ) ≡ 2 ^ b [MOD 10 ^ m] ↔ a ≡ b [MOD 4 * 5 ^ (m - 1)] := by
  have htwo : (2 ^ a : ℕ) ≡ 2 ^ b [MOD 2 ^ m] :=
    (pow_dvd_pow 2 ha).modEq_zero_nat.trans (pow_dvd_pow 2 hb).zero_modEq_nat
  have hfinite : IsOfFinOrder (2 : ZMod (5 ^ m)) := by
    rw [← orderOf_pos_iff, orderOf_two_zmod_five_pow hm]
    positivity
  change (2 ^ a : ℕ) ≡ 2 ^ b [MOD (2 * 5) ^ m] ↔ _
  rw [mul_pow, ← Nat.modEq_and_modEq_iff_modEq_mul (coprime_two_pow_five_pow m m),
    and_iff_right htwo, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, hfinite.pow_eq_pow_iff_modEq, orderOf_two_zmod_five_pow hm]

#print axioms padicValNat_two_pow_four_mul_sub_one
#print axioms orderOf_two_zmod_five_pow
#print axioms two_pow_mod_ten_pow_iff

end OEIS.A007356


namespace OEIS.A007356

private theorem exists_two_pow_eq_zmod_five_pow {m r : ℕ} (hm : 0 < m) (h5 : ¬ 5 ∣ r) :
    ∃ j : ℕ, (2 : ZMod (5 ^ m)) ^ j = r := by
  let : NeZero (5 ^ m) := ⟨by positivity⟩
  let u : (ZMod (5 ^ m))ˣ :=
    ZMod.unitOfCoprime 2 ((show Nat.Coprime 2 5 by decide).pow_right m)
  have hu : (u : ZMod (5 ^ m)) = 2 := ZMod.coe_unitOfCoprime ..
  obtain ⟨v, hv⟩ := (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_five hm).mpr h5
  let powers : Fin (orderOf u) → (ZMod (5 ^ m))ˣ := fun j => u ^ (j : ℕ)
  have hinj : Function.Injective powers := by
    intro i j hij
    exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt hij)
  have hcard : Fintype.card (Fin (orderOf u)) = Fintype.card (ZMod (5 ^ m))ˣ := by
    rw [Fintype.card_fin, ← orderOf_units, hu, orderOf_two_zmod_five_pow hm,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_five hm]
    simp [mul_comm]
  have hsurj := ((Fintype.bijective_iff_injective_and_card powers).mpr ⟨hinj, hcard⟩).2
  obtain ⟨j, hj⟩ := hsurj v
  refine ⟨j, ?_⟩
  simpa only [powers, Units.val_pow_eq_pow_val, hu, hv] using
    congrArg (fun z : (ZMod (5 ^ m))ˣ => (z : ZMod (5 ^ m))) hj

/-- Every admissible decimal suffix of positive width occurs at arbitrarily
large exponents of two. -/
theorem decimal_suffix_realized {m r : ℕ} (hm : 0 < m) (hr : r < 10 ^ m)
    (h2 : 2 ^ m ∣ r) (h5 : ¬ 5 ∣ r) (N : ℕ) :
    ∃ n ≥ N, (2 ^ n : ℕ) % 10 ^ m = r := by
  obtain ⟨j, hj⟩ := exists_two_pow_eq_zmod_five_pow hm h5
  let period := 4 * 5 ^ (m - 1)
  let n := j + period * (N + m)
  have hperiod : 0 < period := by dsimp [period]; positivity
  have hlarge : N + m ≤ n := by
    have h := Nat.le_mul_of_pos_left (N + m) hperiod
    dsimp only [n]
    omega
  have hpow : (2 : ZMod (5 ^ m)) ^ period = 1 := by
    change (2 : ZMod (5 ^ m)) ^ (4 * 5 ^ (m - 1)) = 1
    rw [← orderOf_two_zmod_five_pow hm, pow_orderOf_eq_one]
  have hfive : (2 ^ n : ℕ) ≡ r [MOD 5 ^ m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [n]
    rw [pow_add, pow_mul, hpow, one_pow, mul_one, hj]
  have htwo : (2 ^ n : ℕ) ≡ r [MOD 2 ^ m] :=
    (pow_dvd_pow 2 (by omega : m ≤ n)).modEq_zero_nat.trans h2.zero_modEq_nat
  have hcop : (2 ^ m).Coprime (5 ^ m) :=
    ((show Nat.Coprime 2 5 by decide).pow_left m).pow_right m
  have hten : (2 ^ n : ℕ) ≡ r [MOD 10 ^ m] := by
    change (2 ^ n : ℕ) ≡ r [MOD (2 * 5) ^ m]
    rw [mul_pow, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact ⟨htwo, hfive⟩
  exact ⟨n, by omega, Eq.trans hten (Nat.mod_eq_of_lt hr)⟩

#print axioms decimal_suffix_realized

end OEIS.A007356


namespace OEIS.A007356

/-- At each new decimal place, the choices 1 and 2 give opposite parities
after removing the power of two already dividing the suffix. -/
private theorem choose_next_digit (q m : ℕ) :
    ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ 2 ∣ q + 5^m * d := by
  have hodd : Odd ((5 : ℕ)^m) := (by decide : Odd (5 : ℕ)).pow
  obtain ⟨x, hx⟩ := hodd
  by_cases hq : 2 ∣ q
  · exact ⟨2, Or.inr rfl, dvd_add hq (dvd_mul_left _ _)⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [mul_one, hx]
    omega

/-- Every positive width admits a multiple of two to that width, ending in
2 and written exclusively with the digits 1 and 2. -/
theorem one_two_suffix_exists {m : ℕ} (hm : 0 < m) :
    ∃ r : ℕ, r < 10^m ∧ 2^m ∣ r ∧ r % 5 = 2 ∧
      (Nat.digits 10 r).length = m ∧ ∀ d ∈ Nat.digits 10 r, d = 1 ∨ d = 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction j with
  | zero => exact ⟨2, by decide⟩
  | succ j ih =>
    obtain ⟨r, hr, ⟨q, hq⟩, h5, hlen, hds⟩ := ih
    obtain ⟨d, hd, ht, htd⟩ := choose_next_digit q (j+1)
    let s := r + 10^(j+1) * d
    have hs : s = 2^(j+1) * (q + 5^(j+1) * d) := by
      dsimp [s]
      rw [hq, show (10 : ℕ) = 2 * 5 by decide, mul_pow, mul_add, mul_assoc]
    have hdigits : Nat.digits 10 s = Nat.digits 10 r ++ [d] := by
      have h := Nat.digits_append_digits (b := 10) (n := r) (m := d) (by decide)
      have he : Nat.digits 10 d = [d] := by rcases hd with rfl | rfl <;> decide
      rw [hlen, he] at h
      exact h.symm
    refine ⟨s, ?_, ?_, ?_, by simp [hdigits, hlen], ?_⟩
    · dsimp [s]
      rw [pow_succ]
      rcases hd with rfl | rfl <;> omega
    · refine ⟨ht, ?_⟩
      change s = 2 ^ ((j+1)+1) * ht
      rw [hs, htd, pow_succ 2 (j+1), mul_assoc]
    · dsimp [s]
      have hz : (5 : ℕ) ∣ 10^(j+1) := dvd_pow (by decide : (5 : ℕ) ∣ 10) (Nat.succ_ne_zero j)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hz d), h5]
    · intro a ha
      rw [hdigits, List.mem_append, List.mem_singleton] at ha
      exact ha.elim (hds a) (fun e => e ▸ hd)

#print axioms one_two_suffix_exists

/-- No fixed decimal suffix width suffices to detect 666 in all large powers.
Arbitrarily late powers end with a full-width string containing only 1 and 2. -/
theorem arbitrarily_late_one_two_suffix {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ n ≥ N, let ds := Nat.digits 10 ((2^n : ℕ) % 10^m)
             ds.length = m ∧ ∀ d ∈ ds, d = 1 ∨ d = 2 := by
  obtain ⟨r, hr, h2, h5, hlen, hd⟩ := one_two_suffix_exists hm
  obtain ⟨n, hn, he⟩ := decimal_suffix_realized hm hr h2
    (fun h => by rw [Nat.mod_eq_zero_of_dvd h] at h5; contradiction) N
  refine ⟨n, hn, ?_⟩
  simpa only [he] using And.intro hlen hd

#print axioms arbitrarily_late_one_two_suffix

end OEIS.A007356


/-!
# A finite suffix count for OEIS A007356

For `r` aligned three-digit positions in the upper half of a `6*r`-digit suffix,
there are at most `999^r` prefixes compatible with the absence of `666`. Each prefix
interval contains at most `1000^r / 2^(6*r) + 1` multiples of `2^(6*r)`.
-/

namespace OEIS.A007356

/-- The same criterion at a base-1000 digit boundary. -/
theorem infix_666_of_aligned_block {n i : ℕ} (h : n / 1000 ^ i % 1000 = 666) :
    [6, 6, 6] <:+: Nat.digits 10 n := by
  apply infix_666_of_decimal_block (i := 3*i)
  simpa only [pow_mul, show (10 : ℕ)^3 = 1000 by decide] using h

private theorem eq_of_same_blocks {r n m : ℕ} (hn : n < 1000 ^ r) (hm : m < 1000 ^ r)
    (h : ∀ i < r, n / 1000 ^ i % 1000 = m / 1000 ^ i % 1000) : n = m := by
  induction r generalizing n m with
  | zero => simp at hn hm; omega
  | succ r ih =>
    have hlow : n % 1000 = m % 1000 := by simpa using h 0 (by omega)
    have hhigh : n / 1000 = m / 1000 := by
      refine ih ((Nat.div_lt_iff_lt_mul (by decide)).2 ?_)
        ((Nat.div_lt_iff_lt_mul (by decide)).2 ?_) ?_
      · simpa [pow_succ] using hn
      · simpa [pow_succ] using hm
      · intro i hi
        simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i + 1) (by omega)
    rw [← Nat.mod_add_div n 1000, ← Nat.mod_add_div m 1000, hlow, hhigh]

private theorem eq_of_same_interval_indices {n m w q : ℕ} (hq : 0 < q)
    (hn : q ∣ n) (hm : q ∣ m) (hprefix : n / w = m / w)
    (hindex : (n % w) / q = (m % w) / q) : n = m := by
  wlog hle : n ≤ m generalizing n m
  · exact (this hm hn hprefix.symm hindex.symm (by omega)).symm
  have hn_split := Nat.mod_add_div n w
  have hm_split := Nat.mod_add_div m w
  have hn_low := Nat.mod_add_div (n % w) q
  have hm_low := Nat.mod_add_div (m % w) q
  rw [hprefix] at hn_split
  rw [hindex] at hn_low
  have hdiff : m - n < q := by
    have := Nat.mod_lt (m % w) hq
    omega
  by_contra hne
  exact (not_le_of_gt hdiff) (Nat.le_of_dvd (by omega) (Nat.dvd_sub hm hn))

/-- The residues divisible by `2^(6*r)` and missing `666` obey the finite suffix bound. -/
theorem card_exceptional_residues_le (r : ℕ) :
    ((Finset.range (10 ^ (6 * r))).filter
      (fun t => 2 ^ (6 * r) ∣ t ∧ ¬ [6, 6, 6] <:+: Nat.digits 10 t)).card ≤
      999 ^ r * (1000 ^ r / 2 ^ (6 * r) + 1) := by
  let w := 1000 ^ r
  let q := 2 ^ (6 * r)
  let residues := (Finset.range (10 ^ (6 * r))).filter
    (fun t => q ∣ t ∧ ¬ [6, 6, 6] <:+: Nat.digits 10 t)
  let choices := {d : Fin 1000 // d ≠ 666}
  have hw : 0 < w := by positivity
  have hq : 0 < q := by positivity
  have hrange : 10 ^ (6 * r) = w * w := by
    dsimp [w]
    rw [show 6 * r = 3 * r + 3 * r by omega, pow_add, pow_mul]
    rfl
  have hmem (t : residues) : t.val < w * w ∧ q ∣ t.val ∧
      ¬ [6, 6, 6] <:+: Nat.digits 10 t.val := by
    simpa only [residues, Finset.mem_filter, Finset.mem_range, hrange, and_assoc] using t.property
  let encode (t : residues) : (Fin r → choices) × Fin (w / q + 1) :=
    (fun i => ⟨⟨(t.val / w) / 1000 ^ i.val % 1000, Nat.mod_lt _ (by decide)⟩, by
      intro heq
      have hval : (t.val / w) / 1000 ^ i.val % 1000 = 666 := congrArg Fin.val heq
      apply (hmem t).2.2
      apply infix_666_of_aligned_block (i := r + i.val)
      simpa only [w, Nat.div_div_eq_div_mul, ← pow_add] using hval⟩,
      ⟨(t.val % w) / q, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt _ hw).le)⟩)
  have hinj : Function.Injective encode := by
    intro t u heq
    apply Subtype.ext
    apply eq_of_same_interval_indices hq (hmem t).2.1 (hmem u).2.1
    · apply eq_of_same_blocks
      · exact (Nat.div_lt_iff_lt_mul hw).2 (hmem t).1
      · exact (Nat.div_lt_iff_lt_mul hw).2 (hmem u).1
      · intro i hi
        exact congrArg (fun p => (p.1 ⟨i, hi⟩).val.val) heq
    · exact congrArg (fun p => p.2.val) heq
  have hchoices : Fintype.card choices = 999 := by
    change Fintype.card {d : Fin 1000 // ¬ d = 666} = 999
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, hchoices, Fintype.card_fin]
    using Fintype.card_le_of_injective encode hinj

#print axioms infix_666_of_aligned_block
#print axioms card_exceptional_residues_le

end OEIS.A007356


/-!
# Density of exponents for which the decimal expansion of 2ⁿ omits 666

Count exponents below N by their period quotient and their final 6r digits. The
resulting proportion is bounded asymptotically by a sum of two geometric terms.
Both terms tend to zero as the suffix width grows.
-/

namespace OEIS.A007356

open Finset Filter
open scoped Topology

/-- In Mathlib's least-significant-first order, the digits of the decimal remainder form a prefix. -/
theorem remainder_digits_prefix (n w : ℕ) :
    Nat.digits 10 (n % 10 ^ w) <+: Nat.digits 10 n := by
  by_cases h : n < 10 ^ w
  · simp [Nat.mod_eq_of_lt h]
  let a := n % 10 ^ w
  have ha : (Nat.digits 10 a).length ≤ w :=
    (Nat.digits_length_le_iff (by decide) a).mpr (Nat.mod_lt _ (by positivity))
  have hd := Nat.digits_append_zeroes_append_digits (b := 10) (n := a)
    (k := w - (Nat.digits 10 a).length) (m := n / 10 ^ w) (by decide)
    (Nat.div_pos (by omega) (by positivity))
  rw [Nat.add_sub_of_le ha, Nat.mod_add_div] at hd
  exact ⟨_, by simpa only [List.append_assoc] using hd⟩

private def missing (n : ℕ) : Prop := ¬ [6, 6, 6] <:+: Nat.digits 10 (2 ^ n)

private noncomputable def missesBefore (N : ℕ) : ℕ := by
  classical
  exact ((range N).filter missing).card

private theorem counts (N : ℕ) : missesBefore N =
    ((range N).filter fun n => ¬ [6, 6, 6] <:+: Nat.digits 10 (2 ^ n)).card := by
  unfold missesBefore missing
  congr 2

/-- Distribute exceptional exponents into complete periods and a final partial period. -/
private theorem count_by_suffix {w P : ℕ} (N : ℕ)
    (hinj : ∀ m n : ℕ, w ≤ m → w ≤ n → 2 ^ m % 10 ^ w = 2 ^ n % 10 ^ w →
      m % P = n % P) :
    missesBefore N ≤ w + (N / P + 1) *
      ((range (10 ^ w)).filter fun t => 2 ^ w ∣ t ∧ ¬ [6, 6, 6] <:+: Nat.digits 10 t).card := by
  classical
  let S := (range N).filter missing
  let T := (range (10 ^ w)).filter fun t => 2 ^ w ∣ t ∧ ¬ [6, 6, 6] <:+: Nat.digits 10 t
  have split : S = (S.filter fun n => n < w) ∪ (S.filter fun n => w ≤ n) := by
    ext n
    by_cases h : n < w
    · simp [h]
    · simp [h, Nat.le_of_not_lt h]
  have small : (S.filter fun n => n < w).card ≤ w := by
    simpa using card_le_card (t := range w)
      (fun n hn => mem_range.mpr (mem_filter.mp hn).2 : (S.filter fun n => n < w) ⊆ range w)
  have large : (S.filter fun n => w ≤ n).card ≤ (N / P + 1) * T.card := by
    rw [← card_range (N / P + 1), ← card_product]
    apply card_le_card_of_injOn (fun n : ℕ => (n / P, 2 ^ n % 10 ^ w))
    · intro n hn
      obtain ⟨hs, hw⟩ := mem_filter.mp hn
      obtain ⟨hnN, hm⟩ := mem_filter.mp hs
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hnN).le)), ?_⟩
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, ?_⟩
      · exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) w)).mpr (pow_dvd_pow 2 hw)
      · intro hit
        exact hm (hit.trans (remainder_digits_prefix (2 ^ n) w).isInfix)
    · intro m hm n hn he
      have hq := congrArg Prod.fst he
      have hr := hinj m n (mem_filter.mp hm).2 (mem_filter.mp hn).2 (congrArg Prod.snd he)
      change m / P = n / P at hq
      exact (Nat.mod_add_div m P).symm.trans
        (show m % P + P * (m / P) = n by rw [hr, hq, Nat.mod_add_div])
  change S.card ≤ _
  calc
    S.card = ((S.filter fun n => n < w) ∪ (S.filter fun n => w ≤ n)).card := congrArg _ split
    _ ≤ _ := card_union_le ..
    _ ≤ _ := Nat.add_le_add small large

private noncomputable def bound (r : ℕ) : ℝ :=
  (5 / 4 : ℝ) * ((999 / 1000 : ℝ)^r + (999 / 15625 : ℝ)^r)

private theorem bound_tendsTo_zero : Tendsto bound atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 999/1000)
    (by norm_num)).add (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 999/15625) (by norm_num))
  change Tendsto (fun r : ℕ => (5 / 4 : ℝ) * ((999 / 1000 : ℝ)^r + (999 / 15625 : ℝ)^r)) _ _
  simpa using h.const_mul (5 / 4 : ℝ)

private theorem ratio_le_bound (r : ℕ) (hr : 0 < r) :
    (999^r * (1000^r / 2^(6*r) + 1) : ℕ) / (4 * 5^(6*r-1) : ℝ) ≤ bound r := by
  have e : 5 * (5 : ℝ)^(6*r-1) = (15625:ℝ)^r := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 6*r), pow_mul]
    norm_num
  have d : (0:ℝ) < 4*5^(6*r-1) := by positivity
  rw [div_le_iff₀ d]
  push_cast
  have hdiv : ((1000 ^ r / 2 ^ (6*r) : ℕ) : ℝ) ≤ (1000:ℝ)^r / 2^(6*r) := by
    simpa using (Nat.cast_div_le (m := 1000^r) (n := 2^(6*r)) (α := ℝ))
  calc
    _ ≤ (999 : ℝ)^r * ((1000:ℝ)^r / 2^(6*r) + 1) := by gcongr
    _ = bound r * (4 * 5^(6*r-1)) := by
      unfold bound
      rw [show (5:ℝ) / 4 * ((999/1000)^r + (999/15625)^r) * (4 * 5^(6*r-1)) =
        ((999/1000)^r + (999/15625)^r) * (5 * 5^(6*r-1)) by ring, e, add_mul,
        ← mul_pow, ← mul_pow, pow_mul]
      norm_num
      rw [mul_add, mul_one, mul_div_assoc', ← mul_pow, ← div_pow]
      norm_num

/-- Convert a finite periodic cover into an asymptotic bound on the counting fraction. -/
private theorem eventually_below_of_period {w P B : ℕ} (hP : 0 < P)
    (hcount : ∀ N, missesBefore N ≤ w + (N / P + 1) * B)
    {ε : ℝ} (hε : (B : ℝ) / P < ε) :
    ∀ᶠ N : ℕ in atTop, (missesBefore N : ℝ) / N < ε := by
  have lim := tendsto_const_div_atTop_nhds_zero_nat ((w : ℝ) + B)
  filter_upwards [lim.eventually_lt_const (by linarith : 0 < ε - (B : ℝ) / P),
    eventually_ge_atTop (1 : ℕ)] with N hsmall hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hc : (missesBefore N : ℝ) ≤ (w : ℝ) + ((N / P : ℕ) + 1 : ℝ) * B := by
    exact_mod_cast hcount N
  have hdiv : ((N / P : ℕ) : ℝ) ≤ (N : ℝ) / P := Nat.cast_div_le
  have hlarge : (missesBefore N : ℝ) / N ≤ ((w : ℝ) + B) / N + (B : ℝ) / P := by
    calc
      _ ≤ ((w : ℝ) + ((N : ℝ) / P + 1) * B) / N := by gcongr; exact hc.trans (by gcongr)
      _ = _ := by field_simp; ring
  linarith

/-- A finite upper bound on the exceptional exponents below any cutoff, for each
positive choice of suffix parameter. -/
theorem exceptional_count_le (N r : ℕ) (hr : 0 < r) :
    ((range N).filter fun n => ¬ [6, 6, 6] <:+: Nat.digits 10 (2 ^ n)).card ≤
      6*r + (N / (4 * 5^(6*r-1)) + 1) * (999^r * (1000^r / 2^(6*r) + 1)) := by
  have hc := (count_by_suffix (w := 6*r) (P := 4 * 5^(6*r-1)) N (fun m n hm hn he =>
    (two_pow_mod_ten_pow_iff (by omega) hm hn).mp he)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_exceptional_residues_le r)) _)
  rw [← counts]
  exact hc

/-- The fraction of exponents below N whose power of two omits 666 tends to zero. -/
theorem density_zero_missing_666 :
    Tendsto (fun N : ℕ =>
      ((((range N).filter fun n => ¬ [6, 6, 6] <:+: Nat.digits 10 (2 ^ n)).card : ℝ) / N))
      atTop (𝓝 0) := by
  simp_rw [← counts]
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact .of_forall (fun n => lt_of_lt_of_le hx (by positivity))
  · intro ε hε
    obtain ⟨r, hr, hbound⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (bound_tendsTo_zero.eventually_lt_const hε)).exists
    let w := 6 * r
    let P := 4 * 5^(w - 1)
    let B := 999^r * (1000^r / 2^w + 1)
    have hP : 0 < P := by dsimp [P]; positivity
    apply eventually_below_of_period (w := w) (B := B) hP
    · intro N
      rw [counts]
      exact exceptional_count_le N r hr
    · apply lt_of_le_of_lt _ hbound
      simpa [B, P, w] using ratio_le_bound r hr

#print axioms density_zero_missing_666

end OEIS.A007356


namespace OEIS.A007356

open Finset Filter

private abbrev good (n : ℕ) : Prop := [6, 6, 6] <:+: Nat.digits 10 (2 ^ n)

/-- Beyond any cutoff, there is a block of any prescribed finite length in
which every power of two contains 666. -/
theorem arbitrarily_far_good_runs (L N : ℕ) :
    ∃ a ≥ N, ∀ i < L, good (a + i) := by
  classical
  by_cases hL : L = 0
  · subst L
    exact ⟨N, le_rfl, by simp⟩
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  by_contra h
  have bad (m : ℕ) : ∃ i < L, ¬ good (N + m + i) := by
    by_contra! hgood
    exact h ⟨N + m, Nat.le_add_right _ _, hgood⟩
  choose offset hoffset hmiss using bad
  let badBefore (C : ℕ) := (range C).filter fun n => ¬ good n
  have hcount (K : ℕ) : K ≤ (badBefore (N + K + L)).card * L := by
    have hproduct : (range K).card ≤ (badBefore (N + K + L) ×ˢ range L).card := by
      apply card_le_card_of_injOn (fun m : ℕ => (N + m + offset m, offset m))
      · intro m hm
        have hmK := mem_range.mp hm
        have ho := hoffset m
        have hlt : N + m + offset m < N + K + L := by omega
        exact mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_range.mpr hlt, hmiss m⟩, mem_range.mpr ho⟩
      · intro m _ n _ heq
        have he := congrArg Prod.fst heq
        have ho := congrArg Prod.snd heq
        dsimp only at he ho
        omega
    simpa only [card_product, card_range] using hproduct
  have hLp : (0 : ℝ) < L := by exact_mod_cast hLpos
  obtain ⟨D, hD⟩ := eventually_atTop.mp
    (density_zero_missing_666.eventually_lt_const (show (0 : ℝ) < 1 / (2 * L) by positivity))
  let K := max D (N + L)
  let C := N + K + L
  have hKC : K ≤ C := by dsimp [C]; omega
  have hDC : D ≤ C := (le_max_left _ _).trans hKC
  have hCpos : (0 : ℝ) < C := by
    exact_mod_cast (show 0 < C by dsimp [C]; omega)
  have hsmall := hD C hDC
  change ((badBefore C).card : ℝ) / C < 1 / (2 * L) at hsmall
  have hbound := (div_lt_iff₀ hCpos).mp hsmall
  rw [div_mul_eq_mul_div, one_mul] at hbound
  have hstrict := (lt_div_iff₀ (show (0 : ℝ) < 2 * L by positivity)).mp hbound
  have hcountR : (K : ℝ) ≤ (badBefore C).card * (L : ℝ) := by exact_mod_cast hcount K
  have hCK : (C : ℝ) ≤ 2 * (K : ℝ) := by
    exact_mod_cast (show C ≤ 2 * K by dsimp [C, K]; omega)
  nlinarith only [hstrict, hcountR, hCK]

/-- Every finite run length occurs on an entire arithmetic progression of
starting exponents, with the first start beyond any prescribed cutoff. -/
theorem recurring_good_runs (L N : ℕ) :
    ∃ a p : ℕ, N ≤ a ∧ 0 < p ∧ ∀ k i : ℕ, i < L → good (a + k * p + i) := by
  obtain ⟨a, ha, hgood⟩ := arbitrarily_far_good_runs L (max N 1)
  have ha₁ : 1 ≤ a := (le_max_right _ _).trans ha
  let p := 4 * 5 ^ (a + L - 1)
  refine ⟨a, p, (le_max_left _ _).trans ha, by dsimp [p]; positivity, ?_⟩
  intro k i hi
  let m := a + i
  have hm : 0 < m := by dsimp [m]; omega
  have hwidth : m - 1 ≤ a + L - 1 := by dsimp [m]; omega
  have hp : 4 * 5 ^ (m - 1) ∣ p := Nat.mul_dvd_mul_left 4 (pow_dvd_pow 5 hwidth)
  have hshift : m ≡ m + k * p [MOD 4 * 5 ^ (m - 1)] := by
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    simpa only [Nat.add_sub_cancel_left] using dvd_mul_of_dvd_right hp k
  have hpow := (two_pow_mod_ten_pow_iff hm le_rfl (Nat.le_add_right _ _)).mpr hshift
  have hfit : 2 ^ m < 10 ^ m := Nat.pow_lt_pow_left (by decide) hm.ne'
  change (2 ^ m : ℕ) % 10 ^ m = 2 ^ (m + k * p) % 10 ^ m at hpow
  rw [Nat.mod_eq_of_lt hfit] at hpow
  have hprefix := remainder_digits_prefix (2 ^ (m + k * p)) m
  rw [← hpow] at hprefix
  have hit := (hgood i hi).trans hprefix.isInfix
  simpa only [m, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hit

#print axioms arbitrarily_far_good_runs
#print axioms recurring_good_runs

end OEIS.A007356


namespace OEIS.A007356

/-- Any decimal suffix of a power with exponent at least its width can start
runs of `L` consecutive powers containing 666. The runs recur on an entire
arithmetic progression of starting exponents beyond the cutoff. -/
theorem recurring_good_runs_with_suffix {m b : ℕ} (hm : 0 < m) (hb : m ≤ b) (L N : ℕ) :
    ∃ a p : ℕ, N ≤ a ∧ 0 < p ∧ ∀ k : ℕ,
      (2 ^ (a + k * p) : ℕ) ≡ 2 ^ b [MOD 10 ^ m] ∧
      ∀ i < L, [6, 6, 6] <:+: Nat.digits 10 (2 ^ (a + k * p + i)) := by
  let period := 4 * 5 ^ (m - 1)
  have hperiod : 0 < period := by dsimp [period]; positivity
  obtain ⟨s, p, hs, hp, hrun⟩ := recurring_good_runs (period + L) (max N m)
  let offset := (b % period + period - s % period) % period
  have hoffset : offset < period := Nat.mod_lt _ hperiod
  have hstart : s + offset ≡ b [MOD period] := by
    have hsmod := Nat.mod_lt s hperiod
    have hsum : s % period + (b % period + period - s % period) = b % period + period := by
      omega
    have hcongr := (Nat.mod_modEq s period).symm.add
      (Nat.mod_modEq (b % period + period - s % period) period)
    rw [hsum, Nat.modEq_add_modulus_iff] at hcongr
    exact hcongr.trans (Nat.mod_modEq b period)
  have hsm : m ≤ s := (le_max_right _ _).trans hs
  have hsN : N ≤ s := (le_max_left _ _).trans hs
  refine ⟨s + offset, p * period, by omega, Nat.mul_pos hp hperiod, ?_⟩
  intro k
  have hshift : s + offset + k * (p * period) ≡ s + offset [MOD period] := by
    rw [← Nat.mul_assoc, Nat.add_mul_modulus_modEq_iff]
  have hlarge : m ≤ s + offset + k * (p * period) := by omega
  refine ⟨(two_pow_mod_ten_pow_iff hm hlarge hb).mpr (hshift.trans hstart), ?_⟩
  intro i hi
  have hindex : s + offset + k * (p * period) + i =
      s + (k * period) * p + (offset + i) := by
    rw [Nat.mul_comm p period, ← Nat.mul_assoc]
    ac_rfl
  rw [hindex]
  exact hrun (k * period) (offset + i) (by omega)

/-- For any positive suffix width, runs of `L` consecutive powers containing
666 recur on a progression whose starting powers end in only 1s and 2s. -/
theorem recurring_good_runs_with_one_two_suffix {m : ℕ} (hm : 0 < m) (L N : ℕ) :
    ∃ a p : ℕ, N ≤ a ∧ 0 < p ∧ ∀ k : ℕ,
      (let ds := Nat.digits 10 ((2 ^ (a + k * p) : ℕ) % 10 ^ m)
       ds.length = m ∧ ∀ d ∈ ds, d = 1 ∨ d = 2) ∧
      ∀ i < L, [6, 6, 6] <:+: Nat.digits 10 (2 ^ (a + k * p + i)) := by
  obtain ⟨b, hb, hsuffix⟩ := arbitrarily_late_one_two_suffix hm m
  obtain ⟨a, p, ha, hp, hrun⟩ := recurring_good_runs_with_suffix hm hb L N
  refine ⟨a, p, ha, hp, ?_⟩
  intro k
  obtain ⟨hcongr, hgood⟩ := hrun k
  have heq : (2 ^ (a + k * p) : ℕ) % 10 ^ m = 2 ^ b % 10 ^ m := hcongr
  exact ⟨by simpa only [heq] using hsuffix, hgood⟩

/-- Arbitrarily late powers of two contain 666 and end in a full-width
suffix whose digits all belong to `{1, 2}`. -/
theorem arbitrarily_late_good_with_one_two_suffix {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ n ≥ N,
      (let ds := Nat.digits 10 ((2 ^ n : ℕ) % 10 ^ m)
       ds.length = m ∧ ∀ d ∈ ds, d = 1 ∨ d = 2) ∧
      [6, 6, 6] <:+: Nat.digits 10 (2 ^ n) := by
  obtain ⟨a, p, ha, _, hrun⟩ := recurring_good_runs_with_one_two_suffix hm 1 N
  obtain ⟨hsuffix, hgood⟩ := hrun 0
  refine ⟨a, ha, ?_, ?_⟩
  · simpa only [Nat.zero_mul, Nat.add_zero] using hsuffix
  · simpa only [Nat.zero_mul, Nat.add_zero] using hgood 0 Nat.zero_lt_one

#print axioms recurring_good_runs_with_suffix
#print axioms recurring_good_runs_with_one_two_suffix
#print axioms arbitrarily_late_good_with_one_two_suffix

end OEIS.A007356


/-! # Asymptotic growth of OEIS A007356 -/

namespace OEIS.A007356

open Finset Filter
open scoped Topology

/-- The offset-one sequence of exponents whose powers of two contain `666` is asymptotic
to its index. -/
theorem tendsto_a007356_div_index :
    Tendsto (fun n : ℕ =>
      (Nat.nth (fun k => [6, 6, 6] <:+: Nat.digits 10 (2 ^ k)) (n - 1) : ℝ) / n)
      atTop (𝓝 1) := by
  classical
  let p : ℕ → Prop := fun k => [6, 6, 6] <:+: Nat.digits 10 (2 ^ k)
  have density : Tendsto (fun N : ℕ => (Nat.count p N : ℝ) / N) atTop (𝓝 1) := by
    have h := density_zero_missing_666.const_sub (1 : ℝ)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hcount : Nat.count p N + ((range N).filter fun k => ¬p k).card = N := by
      rw [Nat.count_eq_card_filter_range]
      simpa using (card_filter_add_card_filter_not (s := range N) p)
    have hcount' : (Nat.count p N : ℝ) +
        (((range N).filter fun k => ¬p k).card : ℝ) = N := by exact_mod_cast hcount
    change 1 - (((range N).filter fun k => ¬p k).card : ℝ) / N = (Nat.count p N : ℝ) / N
    apply (eq_div_iff hN0).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hN0]
    linarith
  have infinite : (Set.ofPred p).Infinite := by
    intro hfinite
    have zeroDensity : Tendsto (fun N : ℕ => (Nat.count p N : ℝ) / N) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat (hfinite.toFinset.card : ℝ)) ?_ ?_
      · intro N
        positivity
      · intro N
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.count_le_card hfinite N))
          (by positivity)
    exact one_ne_zero (tendsto_nhds_unique density zeroDensity)
  let endpoint (n : ℕ) := Nat.nth p (n - 1) + 1
  have endpoints_tendsto : Tendsto endpoint atTop atTop := by
    refine tendsto_atTop_mono (fun n : ℕ => ?_) tendsto_id
    have h := (Nat.nth_strictMono infinite).id_le (n - 1)
    change n - 1 ≤ Nat.nth p (n - 1) at h
    change n ≤ Nat.nth p (n - 1) + 1
    omega
  have ratio : Tendsto (fun n : ℕ => (n : ℝ) / endpoint n) atTop (𝓝 1) := by
    refine (density.comp endpoints_tendsto).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hcount : Nat.count p (endpoint n) = n := by
      change Nat.count p (Nat.nth p (n - 1) + 1) = n
      rw [Nat.count_nth_succ_of_infinite infinite]
      omega
    simp only [Function.comp_apply, hcount]
  have h := (ratio.inv₀ one_ne_zero).sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  simp only [inv_div, inv_one, sub_zero] at h
  refine h.congr (fun n => ?_)
  change ((Nat.nth p (n - 1) + 1 : ℕ) : ℝ) / n - 1 / n = (Nat.nth p (n - 1) : ℝ) / n
  push_cast
  rw [add_div, add_sub_cancel_right]

#print axioms tendsto_a007356_div_index

end OEIS.A007356


/-!
# An explicit power saving for the exceptional exponents

The suffix bound controls the exceptional count at the cutoffs `15625 ^ r`.
Monotonicity extends this bound to every positive cutoff.
-/

namespace OEIS.A007356

open Finset

local notation "misses" => fun N : ℕ =>
  card (filter (fun n => ¬ [6, 6, 6] <:+: Nat.digits 10 (2 ^ n)) (range N))

private theorem misses_mono : Monotone misses := by
  intro N M h
  exact card_le_card (filter_subset_filter _ (range_subset_range.mpr h))

private theorem quotient_at_power (r : ℕ) (hr : 0 < r) :
    15625 ^ r / (4 * 5 ^ (6 * r - 1)) = 1 := by
  have heq : (15625 : ℕ) ^ r = 5 * 5 ^ (6 * r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 6 * r), pow_mul]
    rfl
  have hpos : 0 < (5 : ℕ) ^ (6 * r - 1) := by positivity
  apply Nat.div_eq_of_lt_le
  · rw [one_mul, heq]
    omega
  · rw [heq]
    omega

private theorem residue_bound_le (r : ℕ) :
    999 ^ r * (1000 ^ r / 2 ^ (6 * r) + 1) ≤ 2 * 15610 ^ r := by
  have hmain : 999 ^ r * (1000 ^ r / 64 ^ r) ≤ (15610 : ℕ) ^ r := by
    apply Nat.le_of_mul_le_mul_right (c := 64 ^ r) _ (by positivity)
    calc
      _ = 999 ^ r * (1000 ^ r / 64 ^ r * 64 ^ r) := by rw [mul_assoc]
      _ ≤ 999 ^ r * 1000 ^ r := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = (999 * 1000) ^ r := (mul_pow ..).symm
      _ ≤ (15610 * 64) ^ r := Nat.pow_le_pow_left (by decide) _
      _ = 15610 ^ r * 64 ^ r := mul_pow ..
  have hsmall : (999 : ℕ) ^ r ≤ 15610 ^ r := Nat.pow_le_pow_left (by decide) _
  rw [pow_mul, show (2 : ℕ) ^ 6 = 64 by decide, mul_add, mul_one, two_mul]
  exact Nat.add_le_add hmain hsmall

/-- On the cutoffs `15625 ^ r`, the exceptional count is at most `10 * 15610 ^ r`. -/
theorem exceptional_count_le_on_powers (r : ℕ) (hr : 0 < r) :
    misses (15625 ^ r) ≤ 10 * 15610 ^ r := by
  have hcount := exceptional_count_le (15625 ^ r) r hr
  rw [quotient_at_power r hr] at hcount
  have hres := residue_bound_le r
  have hrpow : r ≤ (15610 : ℕ) ^ r := (Nat.lt_pow_self (by decide)).le
  refine hcount.trans ?_
  omega

/-- The exponent in the power-saving estimate for exceptional powers of two. -/
noncomputable def exceptionalExponent : ℝ := Real.log 15610 / Real.log 15625

theorem exceptionalExponent_pos_and_lt_one : 0 < exceptionalExponent ∧ exceptionalExponent < 1 := by
  have hden := Real.log_pos (by norm_num : (1 : ℝ) < 15625)
  unfold exceptionalExponent
  exact ⟨div_pos (Real.log_pos (by norm_num)) hden,
    (div_lt_one hden).mpr (Real.log_lt_log (by norm_num) (by norm_num))⟩

private theorem cutoff_rpow (r : ℕ) :
    ((15625 : ℝ) ^ r) ^ exceptionalExponent = (15610 : ℝ) ^ r := by
  have hbase : (15625 : ℝ) ^ exceptionalExponent = 15610 := by
    have hden := (Real.log_pos (by norm_num : (1 : ℝ) < 15625)).ne'
    rw [Real.rpow_def_of_pos (by norm_num), exceptionalExponent, mul_div_left_comm,
      div_self hden, mul_one, Real.exp_log (by norm_num)]
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num), hbase]

/-- The exceptional count grows at most as `156100 * N ^ exceptionalExponent`. -/
theorem exceptional_count_le_power (N : ℕ) (hN : 0 < N) :
    (misses N : ℝ) ≤ 156100 * (N : ℝ) ^ exceptionalExponent := by
  let r := Nat.log 15625 N
  have hlow : (15625 : ℕ) ^ r ≤ N := Nat.pow_log_le_self _ hN.ne'
  have hhigh : N < (15625 : ℕ) ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hcount := (misses_mono hhigh.le).trans (exceptional_count_le_on_powers (r + 1) (by omega))
  have hcast : (misses N : ℝ) ≤ 10 * (15610 : ℝ) ^ (r + 1) := by exact_mod_cast hcount
  have hreal : (15625 : ℝ) ^ r ≤ N := by exact_mod_cast hlow
  have hrpow : (15610 : ℝ) ^ r ≤ (N : ℝ) ^ exceptionalExponent := by
    rw [← cutoff_rpow r]
    exact Real.rpow_le_rpow (by positivity) hreal exceptionalExponent_pos_and_lt_one.1.le
  calc
    _ ≤ 10 * (15610 : ℝ) ^ (r + 1) := hcast
    _ = 156100 * (15610 : ℝ) ^ r := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrpow (by norm_num)

#print axioms exceptional_count_le_on_powers
#print axioms exceptional_count_le_power

end OEIS.A007356
