import Mathlib
/-! Necessary conditions for rationally derived quartics, verified by Codex for @kedev. -/

/-! ## Affine -/

namespace Quartic

open Polynomial

/-- Translating a factored quartic by its root `a` preserves splitting of its first
and second formal derivatives. -/
theorem translate_derivatives_split {K : Type*} [CommRing K] (a b c d : K) :
    let p := (X - C a) * (X - C b) * (X - C c) * (X - C d)
    let q := X * (X - C (b - a)) * (X - C (c - a)) * (X - C (d - a))
    p.derivative.Splits → p.derivative.derivative.Splits →
      q.derivative.Splits ∧ q.derivative.derivative.Splits := by
  intro p q h₁ h₂
  have hq : q = p.comp (X + C a) := by
    dsimp only [p, q]
    simp only [mul_comp, sub_comp, X_comp, C_comp, map_sub]
    ring
  simpa only [hq, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
    using And.intro (h₁.comp_X_add_C a) (h₂.comp_X_add_C a)

end Quartic

/-! ## IntegralTransport -/

open Polynomial

namespace Quartic

/-- The monic quartic with roots (r,a,b,c). -/
noncomputable def fourRoots {R : Type*} [CommRing R] (r a b c : R) : R[X] :=
  (X - C r) * (X - C a) * (X - C b) * (X - C c)

noncomputable def firstCubic (s t v : ℚ) : ℚ[X] :=
  C 4 * X ^ 3 - C (3 * s) * X ^ 2 + C (2 * t) * X - C v

noncomputable def secondQuadratic (s t : ℚ) : ℚ[X] :=
  C 12 * X ^ 2 - C (6 * s) * X + C (2 * t)

private lemma expand_at_zero (a b c : ℚ) :
    fourRoots 0 a b c = X ^ 4 - C (a + b + c) * X ^ 3 +
      C (a * b + a * c + b * c) * X ^ 2 - C (a * b * c) * X := by
  simp only [fourRoots, map_zero, sub_zero, map_add, map_mul]
  ring

lemma derivative_at_zero (a b c : ℚ) :
    derivative (fourRoots 0 a b c) =
      firstCubic (a + b + c) (a * b + a * c + b * c) (a * b * c) := by
  rw [expand_at_zero]
  simp only [firstCubic, derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow,
    derivative_X, mul_one]
  norm_num [pow_one]
  ring

lemma second_derivative_at_zero (a b c : ℚ) :
    derivative (derivative (fourRoots 0 a b c)) =
      secondQuadratic (a + b + c) (a * b + a * c + b * c) := by
  rw [derivative_at_zero]
  simp only [firstCubic, secondQuadratic, derivative_add, derivative_sub, derivative_C_mul,
    derivative_X_pow, derivative_X, derivative_C, sub_zero, mul_one]
  norm_num [pow_one, map_mul, map_ofNat]
  ring

private lemma scaled_cubic_root {s t v : ℤ} {x : ℚ}
    (hx : 4 * x ^ 3 - 3 * s * x ^ 2 + 2 * t * x - v = 0) :
    ∃ u : ℤ, (u : ℚ) = 4 * x := by
  let p : ℤ[X] := X ^ 3 - C (3 * s) * X ^ 2 + C (8 * t) * X - C (16 * v)
  have hp : p.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one 3
    · dsimp [p]
      compute_degree!
    · simp only [p, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C]
      norm_num
  apply isInteger_of_is_root_of_monic hp (r := 4 * x)
  simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
    Int.coe_castRingHom, Int.cast_ofNat]
  linear_combination 16 * hx

private lemma scaled_quadratic_root {s t : ℤ} {y : ℚ}
    (hy : 12 * y ^ 2 - 6 * s * y + 2 * t = 0) :
    ∃ w : ℤ, (w : ℚ) = 6 * y := by
  let p : ℤ[X] := X ^ 2 - C (3 * s) * X + C (6 * t)
  have hp : p.Monic := (isMonicOfDegree_sub_add_two (3 * s) (6 * t)).monic
  apply isInteger_of_is_root_of_monic hp (r := 6 * y)
  simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
    Int.coe_castRingHom, Int.cast_ofNat]
  linear_combination 3 * hy

private lemma integer_witnesses {s t v : ℤ}
    (h₁ : (firstCubic s t v).Splits) (h₂ : (secondQuadratic s t).Splits) :
    ∃ U D₁ D₂ : ℤ,
      U ^ 3 - 3 * s * U ^ 2 + 8 * t * U - 16 * v = 0 ∧
      D₁ ^ 2 = -3 * U ^ 2 + 6 * s * U + 9 * s ^ 2 - 32 * t ∧
      D₂ ^ 2 = 9 * s ^ 2 - 24 * t := by
  have hdeg₁ : (firstCubic (s : ℚ) t v).degree = 3 := by
    unfold firstCubic
    compute_degree!
  have hdeg₂ : (secondQuadratic (s : ℚ) t).degree = 2 := by
    unfold secondQuadratic
    compute_degree!
  obtain ⟨x, hx⟩ := h₁.exists_eval_eq_zero (by rw [hdeg₁]; decide)
  obtain ⟨y, hy⟩ := h₂.exists_eval_eq_zero (by rw [hdeg₂]; decide)
  simp only [firstCubic, secondQuadratic, eval_add, eval_sub, eval_mul, eval_pow,
    eval_C, eval_X] at hx hy
  let q : ℚ[X] := C 4 * X ^ 2 + C (4 * x - 3 * s) * X +
    C (4 * x ^ 2 - 3 * s * x + 2 * t)
  have hfactor : firstCubic (s : ℚ) t v = (X - C x) * q := by
    have hC := congrArg (C : ℚ →+* ℚ[X]) hx
    simp only [firstCubic, q, map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat] at hC ⊢
    linear_combination hC
  have hne : firstCubic (s : ℚ) t v ≠ 0 := by
    intro h
    rw [h, degree_zero] at hdeg₁
    contradiction
  have hq : q.Splits := h₁.of_dvd hne ⟨X - C x, by rw [hfactor, mul_comm]⟩
  have hdegq : q.degree = 2 := by
    dsimp [q]
    compute_degree!
  obtain ⟨z, hz⟩ := hq.exists_eval_eq_zero (by rw [hdegq]; decide)
  simp only [q, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hz
  obtain ⟨U, hU⟩ := scaled_cubic_root hx
  obtain ⟨V, hV⟩ := scaled_quadratic_root hy
  have hz' : 4 * z ^ 3 - 3 * (s : ℚ) * z ^ 2 + 2 * t * z - v = 0 := by
    have hzprod := congrArg (eval z) hfactor
    simp only [firstCubic, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hzprod
    have hqz : q.eval z = 0 := by
      simpa only [q, eval_add, eval_mul, eval_C, eval_pow, eval_X] using hz
    rw [hqz, mul_zero] at hzprod
    exact hzprod
  obtain ⟨W, hW⟩ := scaled_cubic_root hz'
  refine ⟨U, 2 * W + U - 3 * s, 2 * V - 3 * s, ?_, ?_, ?_⟩
  · exact_mod_cast (show (U : ℚ) ^ 3 - 3 * s * (U : ℚ) ^ 2 +
        8 * t * (U : ℚ) - 16 * v = 0 by
      rw [hU]
      linear_combination 16 * hx)
  · exact_mod_cast (show (2 * (W : ℚ) + (U : ℚ) - 3 * s) ^ 2 =
        -3 * (U : ℚ) ^ 2 + 6 * s * (U : ℚ) + 9 * (s : ℚ) ^ 2 - 32 * t by
      rw [hU, hW]
      linear_combination 16 * hz)
  · exact_mod_cast (show (2 * (V : ℚ) - 3 * s) ^ 2 = 9 * (s : ℚ) ^ 2 - 24 * t by
      rw [hV]
      linear_combination 12 * hy)

/-- Splitting of the first two derivatives gives integral critical-point and
discriminant witnesses in the coordinate translated by one root. -/
theorem integral_witnesses_at_root (r a b c : ℤ)
    (h₁ : (derivative (fourRoots (r : ℚ) a b c)).Splits)
    (h₂ : (derivative (derivative (fourRoots (r : ℚ) a b c))).Splits) :
    let A := a - r
    let B := b - r
    let C := c - r
    let s := A + B + C
    let t := A * B + A * C + B * C
    let v := A * B * C
    ∃ U D₁ D₂ : ℤ,
      U ^ 3 - 3 * s * U ^ 2 + 8 * t * U - 16 * v = 0 ∧
      D₁ ^ 2 = -3 * U ^ 2 + 6 * s * U + 9 * s ^ 2 - 32 * t ∧
      D₂ ^ 2 = 9 * s ^ 2 - 24 * t := by
  obtain ⟨h₁', h₂'⟩ := translate_derivatives_split (r : ℚ) a b c h₁ h₂
  have heq (A B C' : ℚ) : X * (X - C A) * (X - C B) * (X - C C') =
      fourRoots 0 A B C' := by simp [fourRoots]
  simp only [heq, derivative_at_zero] at h₁'
  simp only [heq, second_derivative_at_zero] at h₂'
  dsimp only
  apply integer_witnesses
  · push_cast
    exact h₁'
  · push_cast
    exact h₂'

end Quartic

/-! ## Collision -/

namespace Quartic

/-- Product of the six pairwise differences for roots 0, a, b, c, up to sign. -/
def differences {R : Type*} [CommRing R] (a b c : R) : R :=
  a * b * c * (a - b) * (a - c) * (b - c)

def triple {R : Type*} [Zero R] (a b c : R) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) ∨ (a = b ∧ b = c)

/-- A collision without a partition into two distinct pairs. -/
def pattern19 {R : Type*} [CommRing R] (a b c : R) : Prop :=
  differences a b c = 0 ∧
  ((a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b) → a = 0 ∧ b = 0 ∧ c = 0)

/-- A finite necessary-condition test on the two normalized slices. -/
def certificate (p : ℕ) [NeZero p] (shape : ZMod p → ZMod p → ZMod p → Prop) : Prop :=
  ∀ a : ZMod p, (a = 0 ∨ a = 1) → ∀ b c : ZMod p, ¬ shape a b c →
    let s := a + b + c
    let t := a * b + a * c + b * c
    (∃ k : ZMod p, k ^ 2 = 9 * s ^ 2 - 24 * t) →
    ∀ u : ZMod p, u ^ 3 - 3 * s * u ^ 2 + 8 * t * u - 16 * a * b * c = 0 →
      ¬ ∃ k : ZMod p, k ^ 2 = -3 * u ^ 2 + 6 * s * u + 9 * s ^ 2 - 32 * t

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem seven : certificate 7 triple := by
  intro a ha
  rcases ha with rfl | rfl <;> unfold triple <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem nineteen : certificate 19 pattern19 := by
  intro a ha
  rcases ha with rfl | rfl <;> unfold pattern19 differences <;> decide +kernel

/-- Reduce the integral witnesses directly. Normalize a nonzero first difference to one.
When it already vanishes, the zero slice of the certificate applies directly. -/
theorem use_certificate (p : ℕ) [Fact p.Prime]
    (shape : ZMod p → ZMod p → ZMod p → Prop) (hc : certificate p shape)
    (unscale : ∀ (w a b c : ZMod p), w ≠ 0 → shape (w * a) (w * b) (w * c) → shape a b c)
    (a b c u k₁ k₂ : ℤ)
    (hu : u ^ 3 - 3 * (a + b + c) * u ^ 2 + 8 * (a * b + a * c + b * c) * u - 16 * (a * b * c) = 0)
    (hk₁ : k₁^2 = -3 * u ^ 2 + 6 * (a + b + c) * u + 9 * (a + b + c)^2 - 32 * (a * b + a * c + b * c))
    (hk₂ : k₂^2 = 9 * (a + b + c)^2 - 24 * (a * b + a * c + b * c)) :
    shape a b c := by
  have hu' := congrArg (fun n : ℤ => (n : ZMod p)) hu
  have hk₁' := congrArg (fun n : ℤ => (n : ZMod p)) hk₁
  have hk₂' := congrArg (fun n : ℤ => (n : ZMod p)) hk₂
  push_cast at hu' hk₁' hk₂'
  let w : ZMod p := if (a : ZMod p) = 0 then 1 else (a : ZMod p)⁻¹
  have hw : w ≠ 0 := by dsimp [w]; split <;> simp_all
  have hwa : w * a = 0 ∨ w * a = 1 := by dsimp [w]; split <;> simp_all
  apply unscale w a b c hw
  by_contra h
  apply hc _ hwa _ _ h ⟨w * k₂, ?_⟩ (w * u) ?_ ⟨w * k₁, ?_⟩
  · linear_combination w ^ 2 * hk₂'
  · linear_combination w ^ 3 * hu'
  · linear_combination w ^ 2 * hk₁'

/-- If a monic quartic has integer roots and its first two derivatives split over ℚ,
then three of its roots agree modulo seven. Modulo nineteen some pair agrees and
two distinct pairs cannot occur as the full multiplicity pattern. -/
theorem root_patterns (r a b c : ℤ)
    (h₁ : (fourRoots (r : ℚ) a b c).derivative.Splits)
    (h₂ : (fourRoots (r : ℚ) a b c).derivative.derivative.Splits) :
    triple ((a - r : ℤ) : ZMod 7) (b - r : ℤ) (c - r : ℤ) ∧
      pattern19 ((a - r : ℤ) : ZMod 19) (b - r : ℤ) (c - r : ℤ) := by
  obtain ⟨u, k₁, k₂, hu, hk₁, hk₂⟩ := integral_witnesses_at_root r a b c h₁ h₂
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  constructor
  · apply use_certificate 7 _ seven _ _ _ _ _ _ _ hu hk₁ hk₂
    intro w x y z hw h
    simpa [triple, hw] using h
  · apply use_certificate 19 _ nineteen _ _ _ _ _ _ _ hu hk₁ hk₂
    intro w x y z hw h
    simpa [pattern19, differences, ← mul_sub, hw] using h

end Quartic

/-! ## Discriminant -/

namespace Quartic

private theorem difference_dvd {m : ℕ} {a b : ℤ} (h : (a : ZMod m) = (b : ZMod m)) :
    (m : ℤ) ∣ a - b :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub b a m).mp h.symm

/-- If three roots coincide modulo `m`, their three pairwise differences each
supply one factor of `m` in the product of all six differences. -/
theorem cube_dvd_differences_of_triple {m : ℕ} {a b c : ℤ}
    (h : triple (a : ZMod m) (b : ZMod m) (c : ZMod m)) :
    (m : ℤ) ^ 3 ∣ differences a b c := by
  have dvd_zero {x : ℤ} (hx : (x : ZMod m) = 0) : (m : ℤ) ∣ x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x m).mp hx
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩ | ⟨hab, hbc⟩
  · obtain ⟨x, hx⟩ := dvd_zero ha
    obtain ⟨y, hy⟩ := dvd_zero hb
    refine ⟨x * y * c * (x - y) * (a - c) * (b - c), ?_⟩
    rw [differences, hx, hy]
    ring
  · obtain ⟨x, hx⟩ := dvd_zero ha
    obtain ⟨z, hz⟩ := dvd_zero hc
    refine ⟨x * b * z * (a - b) * (x - z) * (b - c), ?_⟩
    rw [differences, hx, hz]
    ring
  · obtain ⟨y, hy⟩ := dvd_zero hb
    obtain ⟨z, hz⟩ := dvd_zero hc
    refine ⟨a * y * z * (a - b) * (a - c) * (y - z), ?_⟩
    rw [differences, hy, hz]
    ring
  · obtain ⟨x, hx⟩ := difference_dvd hab
    obtain ⟨y, hy⟩ := difference_dvd (hab.trans hbc)
    obtain ⟨z, hz⟩ := difference_dvd hbc
    refine ⟨a * b * c * x * y * z, ?_⟩
    rw [differences, hx, hy, hz]
    ring

/-- The product of the six differences of integral roots is divisible by
`7^3 * 19 = 6517` when the first two derivatives split over the rationals. -/
theorem dvd_differences_6517 (r a b c : ℤ)
    (h₁ : (fourRoots (r : ℚ) a b c).derivative.Splits)
    (h₂ : (fourRoots (r : ℚ) a b c).derivative.derivative.Splits) :
    6517 ∣ differences (a - r) (b - r) (c - r) := by
  obtain ⟨h7, h19⟩ := root_patterns r a b c h₁ h₂
  have h₇ := cube_dvd_differences_of_triple h7
  have h₁₉ : (19 : ℤ) ∣ differences (a - r) (b - r) (c - r) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [differences, Int.cast_mul, Int.cast_sub] using h19.1
  have hcop : IsCoprime (7 ^ 3 : ℤ) 19 := ⟨1, -18, by norm_num⟩
  simpa only [show (7 ^ 3 : ℤ) * 19 = 6517 by norm_num] using hcop.mul_dvd h₇ h₁₉

/-- Primitive integer differences cannot all vanish modulo any integer
greater than one. -/
theorem primitive_noncollapse {m : ℕ} (hm : 1 < m) {a b c : ℤ}
    (hprim : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1) :
    ¬ ((a : ZMod m) = 0 ∧ (b : ZMod m) = 0 ∧ (c : ZMod m) = 0) := by
  rintro ⟨ha, hb, hc⟩
  have dvd_abs {x : ℤ} (hx : (x : ZMod m) = 0) : m ∣ x.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd x m).mp hx))
  have hd := Nat.dvd_gcd (dvd_abs ha) (Nat.dvd_gcd (dvd_abs hb) (dvd_abs hc))
  rw [hprim] at hd
  exact (not_le_of_gt hm) (Nat.le_of_dvd Nat.one_pos hd)

end Quartic

/-! ## RationalRoots -/

namespace Quartic

open Polynomial

private lemma scale_fourRoots (l r a b c : ℚ) :
    (fourRoots r a b c).scaleRoots l = fourRoots (l * r) (l * a) (l * b) (l * c) := by
  have linear (x : ℚ) : (X - C x).scaleRoots l = X - C (l * x) := by
    simpa only [sub_eq_add_neg, map_neg, neg_mul, mul_neg, mul_comm] using X_add_C_scaleRoots (-x) l
  simp only [fourRoots, mul_scaleRoots_of_noZeroDivisors, linear]

private lemma derivative_scale_roots (p : ℚ[X]) (l : ℚ) :
    (p.scaleRoots l).derivative = p.derivative.scaleRoots l := by
  ext n
  simp only [coeff_derivative, coeff_scaleRoots, natDegree_derivative, Nat.sub_sub,
    Nat.add_comm 1 n]
  ac_rfl

/-- Scaling all four roots by a rational factor preserves splitting of the first
two derivatives. -/
theorem scale_derivatives_split (l r a b c : ℚ)
    (h₁ : (fourRoots r a b c).derivative.Splits)
    (h₂ : (fourRoots r a b c).derivative.derivative.Splits) :
    (fourRoots (l * r) (l * a) (l * b) (l * c)).derivative.Splits ∧
      (fourRoots (l * r) (l * a) (l * b) (l * c)).derivative.derivative.Splits := by
  rw [← scale_fourRoots]
  simp only [derivative_scale_roots]
  exact ⟨h₁.scaleRoots l, h₂.scaleRoots l⟩

/-- Every common integer scaling of rational roots with split first and second
derivatives has a product of differences divisible by 6517. -/
theorem dvd_differences_6517_of_rational_roots (r a b c : ℚ) (L R A B C : ℤ)
    (hr : (R : ℚ) = L * r) (ha : (A : ℚ) = L * a)
    (hb : (B : ℚ) = L * b) (hc : (C : ℚ) = L * c)
    (h₁ : (fourRoots r a b c).derivative.Splits)
    (h₂ : (fourRoots r a b c).derivative.derivative.Splits) :
    6517 ∣ differences (A - R) (B - R) (C - R) := by
  obtain ⟨h₁', h₂'⟩ := scale_derivatives_split L r a b c h₁ h₂
  rw [← hr, ← ha, ← hb, ← hc] at h₁' h₂'
  exact dvd_differences_6517 R A B C h₁' h₂'

/-- The product of the four denominators is a positive common integer scale. -/
theorem exists_common_integer_scale (r a b c : ℚ) :
    ∃ L R A B C : ℤ, 0 < L ∧
      (R : ℚ) = L * r ∧ (A : ℚ) = L * a ∧ (B : ℚ) = L * b ∧ (C : ℚ) = L * c := by
  let L : ℤ := (r.den : ℤ) * a.den * b.den * c.den
  have lift (q : ℚ) (h : (q.den : ℤ) ∣ L) : ∃ z : ℤ, (z : ℚ) = L * q := by
    obtain ⟨m, hm⟩ := h
    refine ⟨m * q.num, ?_⟩
    rw [hm]
    push_cast
    conv_rhs =>
      rhs
      rw [← q.num_div_den]
    field_simp
  obtain ⟨R, hr⟩ := lift r ⟨a.den * b.den * c.den, by dsimp only [L]; ring⟩
  obtain ⟨A, ha⟩ := lift a ⟨r.den * b.den * c.den, by dsimp only [L]; ring⟩
  obtain ⟨B, hb⟩ := lift b ⟨r.den * a.den * c.den, by dsimp only [L]; ring⟩
  obtain ⟨C, hc⟩ := lift c ⟨r.den * a.den * b.den, by dsimp only [L]; ring⟩
  exact ⟨L, R, A, B, C, by dsimp only [L]; positivity, hr, ha, hb, hc⟩

end Quartic

/-! ## FourthPowers -/

namespace Quartic

/-- For roots `0`, `a`, `b`, `c`, subtract their sum from four times each root to center
them without dividing by four. The four resulting values have equal fourth powers. -/
def centeredFourthPowers {R : Type*} [CommRing R] (a b c : R) : Prop :=
  let s := a + b + c
  (-s) ^ 4 = (4 * a - s) ^ 4 ∧
  (-s) ^ 4 = (4 * b - s) ^ 4 ∧
  (-s) ^ 4 = (4 * c - s) ^ 4

/-- A collision is allowed. Otherwise the four centered roots have equal fourth powers. -/
def fourthPowerPattern {R : Type*} [CommRing R] (a b c : R) : Prop :=
  differences a b c ≠ 0 → centeredFourthPowers a b c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem five_fourth_power_certificate : certificate 5 fourthPowerPattern := by
  intro a ha
  rcases ha with rfl | rfl <;>
    unfold fourthPowerPattern centeredFourthPowers differences <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem seventeen_fourth_power_certificate : certificate 17 fourthPowerPattern := by
  intro a ha
  rcases ha with rfl | rfl <;>
    unfold fourthPowerPattern centeredFourthPowers differences <;> decide +kernel

private theorem fourthPowerPattern_unscale {K : Type*} [Field K] (w a b c : K)
    (hw : w ≠ 0) (h : fourthPowerPattern (w * a) (w * b) (w * c)) :
    fourthPowerPattern a b c := by
  intro hdiff
  have hscaled : differences (w * a) (w * b) (w * c) ≠ 0 := by
    have heq : differences (w * a) (w * b) (w * c) = w ^ 6 * differences a b c := by
      unfold differences
      ring
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 6 hw) hdiff
  have hpowers := h hscaled
  dsimp only [centeredFourthPowers] at hpowers ⊢
  have hw4 := pow_ne_zero 4 hw
  refine ⟨mul_left_cancel₀ hw4 ?_, mul_left_cancel₀ hw4 ?_, mul_left_cancel₀ hw4 ?_⟩
  · linear_combination hpowers.1
  · linear_combination hpowers.2.1
  · linear_combination hpowers.2.2

/-- For integral roots of a monic quartic whose first two derivatives split over
the rationals, distinct roots modulo five or seventeen have equal centered
fourth powers modulo that prime. -/
theorem root_fourth_power_patterns (r a b c : ℤ)
    (h₁ : (fourRoots (r : ℚ) a b c).derivative.Splits)
    (h₂ : (fourRoots (r : ℚ) a b c).derivative.derivative.Splits) :
    fourthPowerPattern ((a - r : ℤ) : ZMod 5) (b - r : ℤ) (c - r : ℤ) ∧
    fourthPowerPattern ((a - r : ℤ) : ZMod 17) (b - r : ℤ) (c - r : ℤ) := by
  obtain ⟨u, k₁, k₂, hu, hk₁, hk₂⟩ := integral_witnesses_at_root r a b c h₁ h₂
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact ⟨use_certificate 5 _ five_fourth_power_certificate fourthPowerPattern_unscale
      _ _ _ _ _ _ hu hk₁ hk₂,
    use_certificate 17 _ seventeen_fourth_power_certificate fourthPowerPattern_unscale
      _ _ _ _ _ _ hu hk₁ hk₂⟩

end Quartic

/-! ## SmallPrimes -/

namespace Quartic

private theorem two_nontriple :
    ∀ a b c : ZMod 2, ¬ triple a b c →
      a + b + c = 0 ∧ a * b + a * c + b * c = 1 := by
  unfold triple
  decide +kernel

private theorem square_mod_sixteen :
    ∀ u v k : ZMod 16, k ^ 2 ≠ 9 * (2 * u) ^ 2 - 24 * (2 * v + 1) := by
  decide +kernel

private theorem triple_two_of_square (a b c k : ℤ)
    (hk : k ^ 2 = 9 * (a + b + c) ^ 2 - 24 * (a * b + a * c + b * c)) :
    triple (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) := by
  by_contra h
  obtain ⟨hs, ht⟩ := two_nontriple _ _ _ h
  have hs' : (2 : ℤ) ∣ a + b + c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    exact hs
  have ht' : (2 : ℤ) ∣ a * b + a * c + b * c - 1 := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ 2).mp
    push_cast
    exact ht.symm
  obtain ⟨u, hu⟩ := hs'
  obtain ⟨v, hv⟩ := ht'
  have hv' : a * b + a * c + b * c = 2 * v + 1 := by omega
  rw [hu, hv'] at hk
  have hk' := congrArg (fun n : ℤ => (n : ZMod 16)) hk
  push_cast at hk'
  exact square_mod_sixteen _ _ _ hk'

private theorem three_triple :
    ∀ a b c : ZMod 3, a * b + a * c + b * c = 0 → triple a b c := by
  unfold triple
  decide +kernel

private theorem triple_three_of_square (a b c k : ℤ)
    (hk : k ^ 2 = 9 * (a + b + c) ^ 2 - 24 * (a * b + a * c + b * c)) :
    triple (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hk3 : (k : ZMod 3) ^ 2 = 0 := by
    have h := congrArg (fun n : ℤ => (n : ZMod 3)) hk
    push_cast at h
    simpa only [show (9 : ZMod 3) = 0 by decide, show (24 : ZMod 3) = 0 by decide,
      zero_mul, sub_zero] using h
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).mp (sq_eq_zero_iff.mp hk3)
  change k = 3 * u at hu
  rw [hu] at hk
  have hd : (3 : ℤ) ∣ 8 * (a * b + a * c + b * c) :=
    ⟨(a + b + c) ^ 2 - u ^ 2, by nlinarith only [hk]⟩
  have ht := Int.dvd_of_dvd_mul_right_of_gcd_one hd (by decide)
  apply three_triple
  have ht' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ht
  push_cast at ht'
  exact ht'

/-- The second-derivative discriminant forces at least three roots to
coincide modulo two and, separately, modulo three. -/
theorem root_patterns_two_three (r a b c : ℤ)
    (h₁ : (fourRoots (r : ℚ) a b c).derivative.Splits)
    (h₂ : (fourRoots (r : ℚ) a b c).derivative.derivative.Splits) :
    triple ((a - r : ℤ) : ZMod 2) (b - r : ℤ) (c - r : ℤ) ∧
    triple ((a - r : ℤ) : ZMod 3) (b - r : ℤ) (c - r : ℤ) := by
  obtain ⟨_, _, k, _, _, hk⟩ := integral_witnesses_at_root r a b c h₁ h₂
  exact ⟨triple_two_of_square _ _ _ k hk, triple_three_of_square _ _ _ k hk⟩

/-- Of two even integers and their difference, at least one is divisible by
four. Their product therefore has at least four factors of two. -/
private theorem sixteen_dvd_triangle {a b : ℤ} (ha : 2 ∣ a) (hb : 2 ∣ b) :
    (2 : ℤ) ^ 4 ∣ a * b * (a - b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hparity : ∀ u v : ZMod 2, u * v * (u - v) = 0 := by decide +kernel
  have hdiv : (2 : ℤ) ∣ x * y * (x - y) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    exact hparity _ _
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨z, ?_⟩
  rw [hx, hy]
  linear_combination 8 * hz

/-- A triple root coincidence modulo two contributes four powers of two
to the product of pairwise differences. -/
theorem two_pow_four_dvd_differences_of_triple {a b c : ℤ}
    (h : triple (a : ZMod 2) (b : ZMod 2) (c : ZMod 2)) :
    (2 : ℤ) ^ 4 ∣ differences a b c := by
  have dvd_zero {x : ℤ} (hx : (x : ZMod 2) = 0) : (2 : ℤ) ∣ x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
  have dvd_diff {x y : ℤ} (hxy : (x : ZMod 2) = (y : ZMod 2)) : (2 : ℤ) ∣ x - y :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub y x 2).mp hxy.symm
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩ | ⟨hab, hbc⟩
  · rw [show differences a b c = (a * b * (a - b)) * (c * (a - c) * (b - c)) by
          unfold differences
          ring]
    exact dvd_mul_of_dvd_left (sixteen_dvd_triangle (dvd_zero ha) (dvd_zero hb)) _
  · rw [show differences a b c = (a * c * (a - c)) * (b * (a - b) * (b - c)) by
          unfold differences
          ring]
    exact dvd_mul_of_dvd_left (sixteen_dvd_triangle (dvd_zero ha) (dvd_zero hc)) _
  · rw [show differences a b c = (b * c * (b - c)) * (a * (a - b) * (a - c)) by
          unfold differences
          ring]
    exact dvd_mul_of_dvd_left (sixteen_dvd_triangle (dvd_zero hb) (dvd_zero hc)) _
  · rw [show differences a b c =
        ((a - c) * (b - c) * ((a - c) - (b - c))) * (a * b * c) by
          unfold differences
          ring]
    exact dvd_mul_of_dvd_left (sixteen_dvd_triangle (dvd_diff (hab.trans hbc)) (dvd_diff hbc)) _

/-- The small-prime obstructions contribute `2^4 * 3^3 = 432`. -/
theorem dvd_differences_432 (r a b c : ℤ)
    (h₁ : (fourRoots (r : ℚ) a b c).derivative.Splits)
    (h₂ : (fourRoots (r : ℚ) a b c).derivative.derivative.Splits) :
    432 ∣ differences (a - r) (b - r) (c - r) := by
  obtain ⟨h2, h3⟩ := root_patterns_two_three r a b c h₁ h₂
  have hcop : IsCoprime (2 ^ 4 : ℤ) (3 ^ 3) := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  simpa only [show (2 ^ 4 : ℤ) * 3 ^ 3 = 432 by norm_num] using
    hcop.mul_dvd (two_pow_four_dvd_differences_of_triple h2) (cube_dvd_differences_of_triple h3)

/-- Together the obstructions modulo two, three, seven, and nineteen give
`2^4 * 3^3 * 7^3 * 19 = 2815344` as a divisor of the root-difference product. -/
theorem dvd_differences_2815344 (r a b c : ℤ)
    (h₁ : (fourRoots (r : ℚ) a b c).derivative.Splits)
    (h₂ : (fourRoots (r : ℚ) a b c).derivative.derivative.Splits) :
    2815344 ∣ differences (a - r) (b - r) (c - r) := by
  have hcop : IsCoprime (432 : ℤ) 6517 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  simpa only [show (432 : ℤ) * 6517 = 2815344 by norm_num] using
    hcop.mul_dvd (dvd_differences_432 r a b c h₁ h₂) (dvd_differences_6517 r a b c h₁ h₂)

end Quartic

/-! ## ExactCriterion -/

namespace Quartic

open Polynomial

/-- Three integer equations for the critical points of a quartic translated
to have a zero root. Here s, t, v are the elementary symmetric coefficients
of its other three roots. -/
def criticalWitnesses (s t v : ℤ) : Prop :=
  ∃ u d e : ℤ,
    u ^ 3 - 3 * s * u ^ 2 + 8 * t * u - 16 * v = 0 ∧
    d ^ 2 = -3 * u ^ 2 + 6 * s * u + 9 * s ^ 2 - 32 * t ∧
    e ^ 2 = 9 * s ^ 2 - 24 * t

private theorem factor_derivatives (s t v u d e : ℚ)
    (hu : u ^ 3 - 3 * s * u ^ 2 + 8 * t * u - 16 * v = 0)
    (hd : d ^ 2 = -3 * u ^ 2 + 6 * s * u + 9 * s ^ 2 - 32 * t)
    (he : e ^ 2 = 9 * s ^ 2 - 24 * t) :
    (firstCubic s t v).Splits ∧ (secondQuadratic s t).Splits := by
  have cubic : firstCubic s t v =
      C 4 * (X - C (u / 4)) * (X - C ((3*s - u + d) / 8)) *
        (X - C ((3*s - u - d) / 8)) := by
    apply Polynomial.funext
    intro x
    simp only [firstCubic, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination (1 / 16) * hu + ((4 * x - u) / 64) * hd
  have quad : secondQuadratic s t =
      C 12 * (X - C ((3*s + e) / 12)) * (X - C ((3*s - e) / 12)) := by
    apply Polynomial.funext
    intro x
    simp only [secondQuadratic, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination (1 / 12) * he
  rw [cubic, quad]
  exact ⟨(((Splits.C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _),
    ((Splits.C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)⟩

/-- The integer tests are jointly sufficient as well as necessary. The three
roots of the first derivative and two roots of the second can be recovered
from the witnesses, including when roots coincide. -/
theorem splits_iff_criticalWitnesses (a b c : ℤ) :
    ((fourRoots 0 (a : ℚ) b c).derivative.Splits ∧
      (fourRoots 0 (a : ℚ) b c).derivative.derivative.Splits) ↔
    criticalWitnesses (a+b+c) (a*b+a*c+b*c) (a*b*c) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    simpa [criticalWitnesses] using integral_witnesses_at_root 0 a b c h₁ h₂
  · rintro ⟨u, d, e, hu, hd, he⟩
    rw [second_derivative_at_zero, derivative_at_zero]
    apply factor_derivatives _ _ _ (u : ℚ) d e
    · exact_mod_cast hu
    · exact_mod_cast hd
    · exact_mod_cast he

end Quartic

/-! ## FourthRootCandidates -/

/-!
# A finite search for the fourth root

Fix natural roots `0 < a < b`. An integral square witness for the second derivative
at a fourth root `c > b` expresses `8 * (a^2 - a*b + b^2)` as a product of two positive
factors. The smaller factor gives a finite set of candidates for `c`.
-/

namespace Quartic

/-- The part of the second-derivative discriminant independent of the last root. -/
def fourthRootOffset (a b : ℕ) : ℕ := 8 * (a ^ 2 + b * (b - a))

private def fourthRootNumerator (a b d : ℕ) : ℕ :=
  fourthRootOffset a b / d - d + 2 * (a + b)

/-- Search the positive factors up to the square root of the discriminant offset.
Keep candidates greater than the first two nonzero roots. -/
def fourthRootCandidates (a b : ℕ) : Finset ℕ :=
  (((Finset.Icc 1 (fourthRootOffset a b).sqrt).filter fun d =>
      d ∣ fourthRootOffset a b ∧ 6 ∣ fourthRootNumerator a b d).image
    fun d => fourthRootNumerator a b d / 6).filter (b < ·)

/-- A square second-derivative discriminant forces the last root into the finite search. -/
theorem fourthRoot_mem_candidates_of_square {a b c : ℕ} (hab : a < b) (hbc : b < c) {e : ℤ}
    (he : e ^ 2 = 9 * ((a : ℤ) + b + c) ^ 2 -
      24 * (a * (b : ℤ) + a * (c : ℤ) + b * (c : ℤ))) :
    c ∈ fourthRootCandidates a b := by
  let N := fourthRootOffset a b
  let x : ℤ := 3 * (c : ℤ) - a - b
  have hxab : 0 < x := by dsimp [x]; omega
  have hN : (N : ℤ) = 8 * ((a : ℤ) ^ 2 - a * (b : ℤ) + (b : ℤ) ^ 2) := by
    dsimp [N, fourthRootOffset]
    push_cast [Nat.cast_sub hab.le]
    ring
  have hNpos : (0 : ℤ) < N := by
    have hb : (0 : ℤ) < b := by omega
    rw [hN]
    nlinarith only [sq_nonneg ((a : ℤ) - b), sq_pos_of_pos hb, sq_nonneg (a : ℤ)]
  have he' : (e.natAbs : ℤ) ^ 2 = x ^ 2 + N := by
    rw [Int.natAbs_sq, hN]
    dsimp [x]
    linear_combination he
  have hlt : x < (e.natAbs : ℤ) :=
    (sq_lt_sq₀ hxab.le (by positivity)).mp (by rw [he']; omega)
  let d := ((e.natAbs : ℤ) - x).toNat
  let j := ((e.natAbs : ℤ) + x).toNat
  have hd : (d : ℤ) = (e.natAbs : ℤ) - x := Int.toNat_of_nonneg (by omega)
  have hj : (j : ℤ) = (e.natAbs : ℤ) + x := Int.toNat_of_nonneg (by omega)
  have hdpos : 0 < d := by omega
  have hdj : d ≤ j := by omega
  have hprod : N = d * j := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [hd, hj]
    linear_combination -he'
  have hdiv : N / d = j := Nat.div_eq_of_eq_mul_right hdpos hprod
  have hsqrt : d ≤ N.sqrt := Nat.le_sqrt.mpr (by
    rw [hprod]
    exact Nat.mul_le_mul_left d hdj)
  have hnum : fourthRootNumerator a b d = 6 * c := by
    unfold fourthRootNumerator
    change N / d - d + 2 * (a + b) = 6 * c
    rw [hdiv]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub hdj]
    rw [hd, hj]
    dsimp [x]
    ring
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ?_, ?_⟩, hbc⟩
  · exact ⟨Finset.mem_Icc.mpr ⟨hdpos, hsqrt⟩, ⟨j, hprod⟩, ⟨c, hnum⟩⟩
  · rw [hnum, Nat.mul_div_cancel_left _ (by decide)]

/-- If both derivatives split, the candidate set contains the fourth root. -/
theorem fourthRoot_mem_candidates {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (h₁ : (fourRoots 0 (a : ℚ) b c).derivative.Splits)
    (h₂ : (fourRoots 0 (a : ℚ) b c).derivative.derivative.Splits) :
    c ∈ fourthRootCandidates a b := by
  obtain ⟨_, _, e, _, _, he⟩ := integral_witnesses_at_root 0 (a : ℤ) b c
    (by simpa using h₁) (by simpa using h₂)
  exact fourthRoot_mem_candidates_of_square hab hbc (by simpa using he)

private def witnessCubic {R : Type*} [CommRing R] (a b c u : R) : R :=
  u ^ 3 - 3 * (a + b + c) * u ^ 2 + 8 * (a * b + a * c + b * c) * u - 16 * a * b * c

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem search_le_twenty : ∀ a b : Fin 21, 0 < a.val → a.val < b.val →
    ∀ c ∈ fourthRootCandidates a.val b.val,
      ¬ ((6517 : ℤ) ∣ differences (a.val : ℤ) (b.val : ℤ) c) ∨
        ¬ ∃ u : ZMod 13, witnessCubic (a.val : ZMod 13) (b.val : ZMod 13) c u = 0 := by
  decide +kernel

/-- When `0 < a < b ≤ 20`, no fourth integral root `c > b` yields a quartic
whose first two derivatives both split over the rationals. -/
theorem not_both_derivatives_split_of_le_twenty {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 20) (hbc : b < c) :
    ¬ ((fourRoots 0 (a : ℚ) b c).derivative.Splits ∧
      (fourRoots 0 (a : ℚ) b c).derivative.derivative.Splits) := by
  rintro ⟨h₁, h₂⟩
  have hc := fourthRoot_mem_candidates hab hbc h₁ h₂
  have h₁' : (fourRoots (0 : ℚ) ((a : ℤ) : ℚ) ((b : ℤ) : ℚ) ((c : ℤ) : ℚ)).derivative.Splits :=
    by simpa using h₁
  have h₂' : (fourRoots (0 : ℚ) ((a : ℤ) : ℚ) ((b : ℤ) : ℚ) ((c : ℤ) : ℚ)).derivative.derivative.Splits :=
    by simpa using h₂
  have hdvd : (6517 : ℤ) ∣ differences (a : ℤ) (b : ℤ) (c : ℤ) := by
    simpa using dvd_differences_6517 0 (a : ℤ) b c h₁' h₂'
  obtain ⟨u, _, _, hu, _, _⟩ := integral_witnesses_at_root 0 (a : ℤ) b c h₁' h₂'
  have hu' : witnessCubic (a : ℤ) b c u = 0 := by
    simpa [witnessCubic, mul_assoc] using hu
  have hmod := congrArg (fun z : ℤ => (z : ZMod 13)) hu'
  dsimp [witnessCubic] at hmod
  push_cast at hmod
  have htest := search_le_twenty ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab c hc
  exact htest.elim (fun h => h hdvd) (fun h => h ⟨u, hmod⟩)

end Quartic

/-! ## ClusterDiscriminant -/

/-!
# The discriminant at a triple cluster

When three integer roots belong to one residue class and the fourth lies outside it,
the discriminant of the first derivative restricts the divided differences of the
three roots.
-/

namespace Quartic

private theorem scaled_cubic_discriminant (s t v u d : ℤ)
    (hu : u ^ 3 - 3 * s * u ^ 2 + 8 * t * u - 16 * v = 0)
    (hd : d ^ 2 = -3 * u ^ 2 + 6 * s * u + 9 * s ^ 2 - 32 * t) :
    (d * (3 * u ^ 2 - 6 * s * u + 8 * t)) ^ 2 =
      64 * (9 * s ^ 2 * t ^ 2 - 32 * t ^ 3 - 27 * s ^ 3 * v -
        108 * v ^ 2 + 108 * s * t * v) := by
  rw [mul_pow, hd]
  linear_combination
    (-27 * u ^ 3 + 81 * s * u ^ 2 - 216 * t * u - 108 * s ^ 3 + 432 * s * t - 432 * v) * hu

/-- If `p` divides the scale of a triple cluster and the fourth root is a unit modulo `p`,
the discriminant of the divided differences is a square modulo `p`. -/
theorem cluster_discriminant_square {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (k a b c : ℤ) (hk : k ≠ 0) (hkp : (p : ℤ) ∣ k) (hc : (c : ZMod p) ≠ 0)
    (h₁ : (fourRoots (0 : ℚ) (↑(k * a : ℤ)) (↑(k * b : ℤ)) c).derivative.Splits)
    (h₂ : (fourRoots (0 : ℚ) (↑(k * a : ℤ)) (↑(k * b : ℤ)) c).derivative.derivative.Splits) :
    ∃ z : ZMod p, z ^ 2 = (a : ZMod p) ^ 2 - (a : ZMod p) * b + (b : ZMod p) ^ 2 := by
  obtain ⟨u, d, _, hu, hd, _⟩ := integral_witnesses_at_root 0 (k * a) (k * b) c
    (by simpa only [Int.cast_zero] using h₁) (by simpa only [Int.cast_zero] using h₂)
  simp only [sub_zero] at hu hd
  let s := k * a + k * b + c
  let t := (k * a) * (k * b) + (k * a) * c + (k * b) * c
  let v := (k * a) * (k * b) * c
  let T := k * a * b + c * (a + b)
  let V := a * b * c
  let M := 9 * s ^ 2 * T ^ 2 - 32 * k * T ^ 3 - 27 * s ^ 3 * V -
    108 * k ^ 2 * V ^ 2 + 108 * s * k * T * V
  let L := d * (3 * u ^ 2 - 6 * s * u + 8 * t)
  have ht : t = k * T := by dsimp [t, T]; ring
  have hv : v = k ^ 2 * V := by dsimp [v, V]; ring
  have hdisc := scaled_cubic_discriminant s t v u d hu hd
  change L ^ 2 = 64 * (9 * s ^ 2 * t ^ 2 - 32 * t ^ 3 - 27 * s ^ 3 * v -
    108 * v ^ 2 + 108 * s * t * v) at hdisc
  have hscale : L ^ 2 = (8 * k) ^ 2 * M := by
    rw [ht, hv] at hdisc
    dsimp only [M]
    linear_combination hdisc
  have hpow : (8 * k) ^ 2 ∣ L ^ 2 := ⟨M, hscale⟩
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hpow
  have hw_sq : w ^ 2 = M := by
    apply mul_left_cancel₀ (a := (8 * k) ^ 2) (pow_ne_zero _ (mul_ne_zero (by decide) hk))
    simpa only [hw, mul_pow] using hscale
  have hk0 : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr hkp
  have hs0 : (s : ZMod p) = c := by dsimp only [s]; push_cast; simp [hk0]
  have hT0 : (T : ZMod p) = (c : ZMod p) * ((a : ZMod p) + b) := by
    dsimp only [T]
    push_cast
    simp [hk0]
  have hV0 : (V : ZMod p) = (a : ZMod p) * b * c := by dsimp only [V]; push_cast; rfl
  let scale := (3 : ZMod p) * (c : ZMod p) ^ 2
  have hscale_ne : scale ≠ 0 := by
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h
      have hdiv := (ZMod.natCast_eq_zero_iff 3 p).mp h
      have hle := Nat.le_of_dvd (by decide : 0 < 3) hdiv
      omega
    exact mul_ne_zero h3 (pow_ne_zero _ hc)
  refine ⟨(w : ZMod p) / scale, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ hscale_ne)]
  have hmod := congrArg (fun n : ℤ => (n : ZMod p)) hw_sq
  dsimp only [M] at hmod
  push_cast at hmod
  rw [hk0, hs0, hT0, hV0] at hmod
  dsimp only [scale]
  linear_combination hmod

end Quartic

/-! ## ClusterSeven -/

namespace Quartic

open Polynomial

local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Dividing the triple cluster at 0 by any nonzero common scale divisible
by seven leaves a square cluster discriminant modulo seven. -/
theorem cluster_seven_square_of_dvd (k a b c : ℤ) (hk₀ : k ≠ 0) (hk : 7 ∣ k)
    (hc : (c : ZMod 7) ≠ 0)
    (h₁ : (fourRoots (0 : ℚ) (↑(k * a : ℤ)) (↑(k * b : ℤ)) c).derivative.Splits)
    (h₂ : (fourRoots (0 : ℚ) (↑(k * a : ℤ)) (↑(k * b : ℤ)) c).derivative.derivative.Splits) :
    ∃ d : ZMod 7, d ^ 2 = (a : ZMod 7) ^ 2 - (a : ZMod 7) * b + (b : ZMod 7) ^ 2 := by
  exact cluster_discriminant_square (p := 7) (by decide) k a b c hk₀ hk hc h₁ h₂

private def localQuad {R : Type*} [CommRing R] (a b w : R) : R :=
  -6 * w ^ 2 + 32 * (a + b) * w - 128 * a * b

private def localCubic {R : Type*} [CommRing R] (a b w : R) : R :=
  w ^ 3 - 6 * (a + b) * w ^ 2 + 32 * a * b * w

/-- At least one root of the first derivative lies in the triple cluster.
Here the critical point is multiplied by eight and then divided by seven. -/
private lemma cluster_critical (a b c : ℤ)
    (h₁ : (fourRoots (0 : ℚ) (↑(7 * a : ℤ)) (↑(7 * b : ℤ)) c).derivative.Splits)
    (h₂ : (fourRoots (0 : ℚ) (↑(7 * a : ℤ)) (↑(7 * b : ℤ)) c).derivative.derivative.Splits) :
    ∃ w : ℤ, c * localQuad a b w + 7 * localCubic a b w = 0 := by
  obtain ⟨U, D, _, hU, hD, _⟩ := integral_witnesses_at_root 0 (7 * a) (7 * b) c
    (by simpa only [Int.cast_zero] using h₁) (by simpa only [Int.cast_zero] using h₂)
  simp only [sub_zero] at hU hD
  let s : ℤ := 7 * a + 7 * b + c
  let t : ℤ := (7 * a) * (7 * b) + (7 * a) * c + (7 * b) * c
  let v : ℤ := (7 * a) * (7 * b) * c
  change U ^ 3 - 3 * s * U ^ 2 + 8 * t * U - 16 * v = 0 at hU
  change D ^ 2 = -3 * U ^ 2 + 6 * s * U + 9 * s ^ 2 - 32 * t at hD
  have h7 : (7 : ZMod 7) = 0 := by decide
  have hs : (s : ZMod 7) = c := by
    dsimp only [s]
    push_cast
    simp [h7]
  have ht : (t : ZMod 7) = 0 := by
    dsimp only [t]
    push_cast
    simp [h7]
  have hv : (v : ZMod 7) = 0 := by
    dsimp only [v]
    push_cast
    simp [h7]
  have hw : ∃ W : ℤ, 7 ∣ W ∧ W ^ 3 - 6 * s * W ^ 2 + 32 * t * W - 128 * v = 0 := by
    by_cases hu₀ : (U : ZMod 7) = 0
    · refine ⟨2 * U, ?_, ?_⟩
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
        push_cast
        rw [hu₀, mul_zero]
      · linear_combination 8 * hU
    · have hu7 := congrArg (fun n : ℤ => (n : ZMod 7)) hU
      push_cast at hu7
      rw [hs, ht, hv] at hu7
      have hprod : (U : ZMod 7) ^ 2 * ((U : ZMod 7) - 3 * c) = 0 := by
        linear_combination hu7
      have hu3 : (U : ZMod 7) = 3 * c :=
        sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hu₀))
      have hd7 := congrArg (fun n : ℤ => (n : ZMod 7)) hD
      push_cast at hd7
      rw [hs, ht, hu3] at hd7
      have hd₀ : (D : ZMod 7) = 0 := sq_eq_zero_iff.mp (by linear_combination hd7)
      let W := 3 * s - U + D
      have hq : W ^ 2 - 2 * (3 * s - U) * W + 4 * (U ^ 2 - 3 * s * U + 8 * t) = 0 := by
        dsimp only [W]
        linear_combination hD
      refine ⟨W, ?_, ?_⟩
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
        dsimp only [W]
        push_cast
        rw [hs, hu3, hd₀, sub_self, add_zero]
      · linear_combination (W - 2 * U) * hq + 8 * hU
  obtain ⟨W, ⟨w, rfl⟩, heq⟩ := hw
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ (a := (49 : ℤ)) (by norm_num)
  dsimp only [s, t, v] at heq
  unfold localQuad localCubic
  linear_combination heq

/-- For a triple cluster at 0, 7a and 7b with an outsider that is a unit
modulo seven, the divided differences satisfy a quadratic residue restriction. -/
theorem cluster_seven_square (a b c : ℤ) (hc : (c : ZMod 7) ≠ 0)
    (h₁ : (fourRoots (0 : ℚ) (↑(7 * a : ℤ)) (↑(7 * b : ℤ)) c).derivative.Splits)
    (h₂ : (fourRoots (0 : ℚ) (↑(7 * a : ℤ)) (↑(7 * b : ℤ)) c).derivative.derivative.Splits) :
    ∃ d : ZMod 7, d ^ 2 = (a : ZMod 7) ^ 2 - (a : ZMod 7) * b + (b : ZMod 7) ^ 2 := by
  exact cluster_seven_square_of_dvd 7 a b c (by norm_num) (dvd_refl 7) hc h₁ h₂

private lemma square_if_distinct :
    ∀ a b d : ZMod 7, a ≠ 0 → b ≠ 0 → a ≠ b →
      d ^ 2 = a ^ 2 - a * b + b ^ 2 → a ^ 2 - a * b + b ^ 2 = 0 := by
  decide +kernel

/-- If all three cluster roots first separate after dividing by seven, their
divided differences lie on the zero locus of the cluster discriminant. -/
theorem cluster_seven_discriminant_zero (a b c : ℤ) (hc : (c : ZMod 7) ≠ 0)
    (ha : (a : ZMod 7) ≠ 0) (hb : (b : ZMod 7) ≠ 0) (hab : (a : ZMod 7) ≠ b)
    (h₁ : (fourRoots (0 : ℚ) (↑(7 * a : ℤ)) (↑(7 * b : ℤ)) c).derivative.Splits)
    (h₂ : (fourRoots (0 : ℚ) (↑(7 * a : ℤ)) (↑(7 * b : ℤ)) c).derivative.derivative.Splits) :
    (a : ZMod 7) ^ 2 - (a : ZMod 7) * b + (b : ZMod 7) ^ 2 = 0 := by
  obtain ⟨d, hd⟩ := cluster_seven_square a b c hc h₁ h₂
  exact square_if_distinct a b d ha hb hab hd

/-- If the divided differences have discriminant `7 * d`, the next digit
of this discriminant is determined by the outsider and the cluster. -/
theorem cluster_seven_discriminant_lift (a b c d : ℤ) (hc : (c : ZMod 7) ≠ 0)
    (hd : a ^ 2 - a * b + b ^ 2 = 7 * d)
    (h₁ : (fourRoots (0 : ℚ) (↑(7 * a : ℤ)) (↑(7 * b : ℤ)) c).derivative.Splits)
    (h₂ : (fourRoots (0 : ℚ) (↑(7 * a : ℤ)) (↑(7 * b : ℤ)) c).derivative.derivative.Splits) :
    2 * (c : ZMod 7) * (d : ZMod 7) + ((a : ZMod 7) + b) ^ 3 = 0 := by
  obtain ⟨w, hw⟩ := cluster_critical a b c h₁ h₂
  let k := -12 * w + 32 * (a + b)
  have hk : c * (k ^ 2 - 1024 * (a ^ 2 - a * b + b ^ 2)) = 168 * localCubic a b w := by
    dsimp only [k]
    unfold localQuad localCubic at hw
    unfold localCubic
    linear_combination -24 * hw
  rw [hd] at hk
  have h7 : (7 : ZMod 7) = 0 := by decide
  have hk7 := congrArg (fun n : ℤ => (n : ZMod 7)) hk
  push_cast at hk7
  simp only [h7, show (168 : ZMod 7) = 0 by decide, zero_mul, mul_zero, sub_zero] at hk7
  have hk₀ : (k : ZMod 7) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hk7).resolve_left hc)
  obtain ⟨K, hK⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 7).mp hk₀
  have hdivide : c * (7 * K ^ 2 - 1024 * d) = 24 * localCubic a b w := by
    rw [hK] at hk
    apply mul_left_cancel₀ (a := (7 : ℤ)) (by norm_num)
    linear_combination hk
  let S : ZMod 7 := (a : ZMod 7) + b
  have hp : (a : ZMod 7) * b = 5 * S ^ 2 := by
    have hd7 := congrArg (fun n : ℤ => (n : ZMod 7)) hd
    push_cast at hd7
    rw [h7, zero_mul] at hd7
    have hS : S ^ 2 = 3 * ((a : ZMod 7) * b) := by
      dsimp only [S]
      linear_combination hd7
    rw [hS, ← mul_assoc, show (5 : ZMod 7) * 3 = 1 by decide, one_mul]
  have hw' : (w : ZMod 7) = 5 * S := by
    dsimp only [k] at hk₀
    push_cast at hk₀
    change (-12 : ZMod 7) * w + 32 * S = 0 at hk₀
    rw [show (-12 : ZMod 7) = 2 by decide, show (32 : ZMod 7) = 4 by decide] at hk₀
    have hlinear : 2 * (w : ZMod 7) = -4 * S := by linear_combination hk₀
    calc
      (w : ZMod 7) = (4 * 2) * (w : ZMod 7) := by
        rw [show (4 : ZMod 7) * 2 = 1 by decide, one_mul]
      _ = 4 * (2 * (w : ZMod 7)) := by ring
      _ = 5 * S := by rw [hlinear, ← mul_assoc, show (4 : ZMod 7) * (-4) = 5 by decide]
  have hcubic : (↑(localCubic a b w) : ZMod 7) = 5 * S ^ 3 := by
    unfold localCubic
    push_cast
    change (w : ZMod 7) ^ 3 - 6 * S * (w : ZMod 7) ^ 2 + 32 * (a : ZMod 7) * b * w =
      5 * S ^ 3
    rw [mul_assoc (32 : ZMod 7) (a : ZMod 7) b, hw', hp]
    calc
      _ = ((5 : ZMod 7) ^ 3 - 6 * 5 ^ 2 + 32 * 5 * 5) * S ^ 3 := by ring
      _ = _ := by rw [show (5 : ZMod 7) ^ 3 - 6 * 5 ^ 2 + 32 * 5 * 5 = 5 by decide]
  have hdivide7 := congrArg (fun n : ℤ => (n : ZMod 7)) hdivide
  push_cast at hdivide7
  rw [h7, zero_mul, zero_sub, show (1024 : ZMod 7) = 2 by decide,
    show (24 : ZMod 7) = 3 by decide, hcubic, ← mul_assoc (3 : ZMod 7) 5,
    show (3 : ZMod 7) * 5 = 1 by decide, one_mul] at hdivide7
  change 2 * (c : ZMod 7) * (d : ZMod 7) + S ^ 3 = 0
  linear_combination -hdivide7

end Quartic

/-! ## ProgressionNormalize -/

namespace Quartic

open Polynomial

/-- Translate by the first root and scale by the denominator of `(t - r) / s`
divided by `s`. The resulting four roots are integers and the first two
derivatives still split over the rationals. -/
theorem normalize_integer_pattern (A B : ℤ) (r s t : ℚ) (hs : s ≠ 0)
    (h₁ : (fourRoots r (r + (A : ℚ) * s) (r + (B : ℚ) * s) t).derivative.Splits)
    (h₂ : (fourRoots r (r + (A : ℚ) * s) (r + (B : ℚ) * s) t).derivative.derivative.Splits) :
    let q := (t - r) / s
    let p := fourRoots (0 : ℚ) ((q.den : ℤ) * A : ℤ) ((q.den : ℤ) * B : ℤ) q.num
    p.derivative.Splits ∧ p.derivative.derivative.Splits := by
  intro q p
  obtain ⟨ht₁, ht₂⟩ := translate_derivatives_split r
    (r + (A : ℚ) * s) (r + (B : ℚ) * s) t h₁ h₂
  have hshift (n : ℤ) : r + (n : ℚ) * s - r = (n : ℚ) * s := by ring
  have htrans : (fourRoots (0 : ℚ) ((A : ℚ) * s) ((B : ℚ) * s) (t - r)).derivative.Splits ∧
      (fourRoots (0 : ℚ) ((A : ℚ) * s) ((B : ℚ) * s) (t - r)).derivative.derivative.Splits := by
    simpa only [fourRoots, map_zero, sub_zero, hshift] using And.intro ht₁ ht₂
  have hscale (n : ℤ) : (q.den : ℚ) / s * ((n : ℚ) * s) = ((q.den : ℤ) * n : ℤ) := by
    push_cast
    field_simp
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hlast : (q.den : ℚ) / s * (t - r) = q.num := by
    calc
      _ = q * (q.den : ℚ) := by dsimp only [q]; ring
      _ = _ := (eq_div_iff hden).mp q.num_div_den.symm
  simpa only [p, mul_zero, hscale, hlast] using
    scale_derivatives_split ((q.den : ℚ) / s) 0 ((A : ℚ) * s) ((B : ℚ) * s)
      (t - r) htrans.1 htrans.2

/-- A divisor greater than one of the reduced denominator cannot divide the numerator. -/
theorem not_dvd_num_of_dvd_den {m : ℕ} (hm : 1 < m) (q : ℚ)
    (hd : (m : ℤ) ∣ (q.den : ℤ)) : ¬ (m : ℤ) ∣ q.num := by
  intro hn
  have hn' : m ∣ q.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hn)
  have hd' : m ∣ q.den := Int.natCast_dvd_natCast.mp hd
  have h := Nat.dvd_gcd hn' hd'
  rw [q.reduced.gcd_eq_one] at h
  exact (not_le_of_gt hm) (Nat.le_of_dvd Nat.one_pos h)

end Quartic

/-! ## RootRatios -/

namespace Quartic

private theorem square_or_denominator_zero :
    ∀ a b k n : ZMod 7, triple (k*a) (k*b) n →
      (∃ d : ZMod 7, d ^ 2 = a ^ 2 - a*b + b ^ 2) ∨ k = 0 := by
  unfold triple
  decide +kernel

/-- In any three rational roots written as r, r+A*s, r+B*s, the Eisenstein
norm of the integer offsets A, B must be a square modulo seven. This condition
on the triple is independent of the value or denominator of the fourth root. -/
theorem three_root_norm_square (A B : ℤ) (r s t : ℚ) (hs : s ≠ 0)
    (h₁ : (fourRoots r (r + A*s) (r + B*s) t).derivative.Splits)
    (h₂ : (fourRoots r (r + A*s) (r + B*s) t).derivative.derivative.Splits) :
    ∃ d : ZMod 7, d ^ 2 = (A : ZMod 7) ^ 2 - A*B + (B : ZMod 7) ^ 2 := by
  let q := (t-r)/s
  let k : ℤ := q.den
  obtain ⟨h₁', h₂'⟩ := normalize_integer_pattern A B r s t hs h₁ h₂
  change (fourRoots 0 ((k*A : ℤ) : ℚ) ((k*B : ℤ) : ℚ) q.num).derivative.Splits at h₁'
  change (fourRoots 0 ((k*A : ℤ) : ℚ) ((k*B : ℤ) : ℚ) q.num).derivative.derivative.Splits at h₂'
  have hp := (root_patterns 0 (k*A) (k*B) q.num (by simpa using h₁') (by simpa using h₂')).1
  simp only [sub_zero, Int.cast_mul] at hp
  rcases square_or_denominator_zero A B k q.num hp with h | hk
  · exact h
  · have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd k 7).mp hk
    have hn : (q.num : ZMod 7) ≠ 0 := by
      intro hz
      exact not_dvd_num_of_dvd_den (by decide : 1 < 7) q hdiv
        ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num 7).mp hz)
    exact cluster_seven_square_of_dvd k A B q.num (by dsimp [k]; positivity) hdiv hn h₁' h₂'

private theorem allowed_ratios :
    ∀ a b d : ZMod 7, d ^ 2 = a ^ 2 - a*b + b ^ 2 →
      a*b*(a-b)*(b-3*a)*(b-5*a) = 0 := by decide +kernel

/-- If A is a unit modulo seven, the slope B/A of the root triple can
only reduce to 0, 1, 3 or 5. -/
theorem seven_dvd_ratio_product (A B : ℤ) (r s t : ℚ) (hs : s ≠ 0)
    (h₁ : (fourRoots r (r + A*s) (r + B*s) t).derivative.Splits)
    (h₂ : (fourRoots r (r + A*s) (r + B*s) t).derivative.derivative.Splits) :
    (7 : ℤ) ∣ A*B*(A-B)*(B-3*A)*(B-5*A) := by
  obtain ⟨d, hd⟩ := three_root_norm_square A B r s t hs h₁ h₂
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
  push_cast
  exact allowed_ratios A B d hd

/-- Three distinct rational roots in arithmetic progression preclude
simultaneous rational splitting of the first and second derivatives. -/
theorem no_three_in_progression (r s t : ℚ) (hs : s ≠ 0) :
    ¬ ((fourRoots r (r+s) (r+2*s) t).derivative.Splits ∧
      (fourRoots r (r+s) (r+2*s) t).derivative.derivative.Splits) := by
  rintro ⟨h₁, h₂⟩
  have h := seven_dvd_ratio_product 1 2 r s t hs (by simpa using h₁) (by simpa using h₂)
  norm_num at h

end Quartic

/-! ## PolynomialProgression -/

namespace Quartic

open Polynomial

theorem splits_cancel_constant {f : ℚ[X]} {c : ℚ} (hc : c ≠ 0)
    (h : (C c * f).Splits) : f.Splits := by
  have h' := h.C_mul c⁻¹
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h'

theorem factor_at_three_roots (p : ℚ[X]) (r b c : ℚ)
    (hdeg : p.natDegree = 4) (hp : p.Splits)
    (hr : p.IsRoot r) (hb : p.IsRoot b) (hc : p.IsRoot c)
    (hbr : b ≠ r) (hcr : c ≠ r) (hcb : c ≠ b) :
    ∃ t : ℚ, p = C p.leadingCoeff * fourRoots r b c t := by
  have hp₀ : p ≠ 0 := by
    intro h
    simp [h] at hdeg
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem ((mem_roots hp₀).mpr hr)
  have mem_tail {x : ℚ} (hx : p.IsRoot x) (hne : x ≠ r) : x ∈ m := by
    have h := (mem_roots hp₀).mpr hx
    rw [hm] at h
    exact (Multiset.mem_cons.mp h).resolve_left hne
  obtain ⟨n, hn⟩ := Multiset.exists_cons_of_mem
    (mem_tail hb hbr)
  have hx₂ := mem_tail hc hcr
  rw [hn] at hx₂
  have hx₂' : c ∈ n :=
    (Multiset.mem_cons.mp hx₂).resolve_left hcb
  obtain ⟨k, hk⟩ := Multiset.exists_cons_of_mem hx₂'
  have hcard := hp.natDegree_eq_card_roots
  rw [hdeg, hm, hn, hk] at hcard
  simp only [Multiset.card_cons] at hcard
  obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp (by omega : k.card = 1)
  refine ⟨t, ?_⟩
  conv_lhs => rw [hp.eq_prod_roots, hm, hn, hk]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, fourRoots]
  ring

/-- A split rational quartic with three roots in a nonconstant arithmetic
progression cannot also have both its first two derivatives split. -/
theorem no_split_derivatives_with_progression_roots (p : ℚ[X]) (r s : ℚ)
    (hdeg : p.natDegree = 4) (hp : p.Splits)
    (hr : p.IsRoot r) (hr₁ : p.IsRoot (r + s)) (hr₂ : p.IsRoot (r + 2 * s))
    (hs : s ≠ 0) : ¬ (p.derivative.Splits ∧ p.derivative.derivative.Splits) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨t, hfactor⟩ := factor_at_three_roots p r (r+s) (r+2*s) hdeg hp hr hr₁ hr₂
    (by intro h; apply hs; linarith) (by intro h; apply hs; linarith) (by intro h; apply hs; linarith)
  have hlc : p.leadingCoeff ≠ 0 := by
    intro h
    have hz := leadingCoeff_eq_zero.mp h
    simp [hz] at hdeg
  apply no_three_in_progression r s t hs
  constructor
  · apply splits_cancel_constant hlc
    rwa [← derivative_C_mul, ← hfactor]
  · apply splits_cancel_constant hlc
    rwa [← derivative_C_mul, ← derivative_C_mul, ← hfactor]

end Quartic

/-! ## PairSums -/

namespace Quartic

open Polynomial

/-- Four roots in parallelogram formation cannot have both derivatives split,
even when endpoints coincide, as long as the first side has nonzero length. -/
theorem no_parallelogram (r s t : ℚ) (hs : s ≠ 0) :
    ¬ ((fourRoots r (r+s) (r+t) (r+s+t)).derivative.Splits ∧
      (fourRoots r (r+s) (r+t) (r+s+t)).derivative.derivative.Splits) := by
  rintro ⟨h₁,h₂⟩
  obtain ⟨h₁',h₂'⟩ := translate_derivatives_split r (r+s) (r+t) (r+s+t) h₁ h₂
  have hshift : fourRoots 0 s t (s+t) = X * (X - C ((r+s)-r)) * (X - C ((r+t)-r)) *
      (X - C ((r+s+t)-r)) := by simp [fourRoots, add_sub_cancel_left, add_sub_right_comm]
  rw [← hshift] at h₁' h₂'
  let q := t/s
  let l : ℚ := q.den / s
  have hl : l*s = q.den := by dsimp [l]; field_simp
  have hq : l*t = q.num := by
    have hz := (eq_div_iff (by exact_mod_cast q.den_nz : (q.den : ℚ) ≠ 0)).mp q.num_div_den.symm
    dsimp [l,q] at *
    convert hz using 1; ring
  obtain ⟨hu,hv⟩ := scale_derivatives_split l 0 s t (s+t) h₁' h₂'
  rw [mul_zero, mul_add, hl, hq] at hu hv
  have h7 := (root_patterns 0 q.den q.num ((q.den : ℤ) + q.num)
    (by simpa using hu) (by simpa using hv)).1
  simp only [sub_zero, Int.cast_add, Int.cast_natCast] at h7
  have table : ∀ a b : ZMod 7, triple a b (a+b) → a = 0 ∧ b = 0 := by
    unfold triple
    decide +kernel
  obtain ⟨hd,hn⟩ := table _ _ h7
  apply not_dvd_num_of_dvd_den (by decide : 1 < 7) q
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (q.den : ℤ) 7).mp (by simpa using hd))
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 7).mp hn

/-- The rational roots of a split quartic with split first and second derivatives
form a Sidon set: every sum determines its unordered pair of summands. -/
theorem root_pair_sums_unique (p : ℚ[X]) (hdeg : p.natDegree = 4) (hp : p.Splits)
    (h₁ : p.derivative.Splits) (h₂ : p.derivative.derivative.Splits)
    (a b c d : ℚ) (ha : p.IsRoot a) (hb : p.IsRoot b) (hc : p.IsRoot c) (hd : p.IsRoot d)
    (hsum : a + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hac : a = c
  · exact Or.inl ⟨hac, by linarith⟩
  by_cases had : a = d
  · exact Or.inr ⟨had, by linarith⟩
  exfalso
  by_cases hab : a = b
  · exact no_split_derivatives_with_progression_roots p c (a-c) hdeg hp hc
      (by simpa using ha) (by convert hd using 1; linarith) (sub_ne_zero.mpr hac) ⟨h₁,h₂⟩
  by_cases hcd : c = d
  · exact no_split_derivatives_with_progression_roots p a (c-a) hdeg hp ha
      (by simpa using hc) (by convert hb using 1; linarith) (sub_ne_zero.mpr (Ne.symm hac)) ⟨h₁,h₂⟩
  obtain ⟨t,ht⟩ := factor_at_three_roots p a c d hdeg hp ha hc hd (Ne.symm hac) (Ne.symm had) (Ne.symm hcd)
  have hlc : p.leadingCoeff ≠ 0 := by
    intro h
    have hz := leadingCoeff_eq_zero.mp h
    simp [hz] at hdeg
  have he := hb
  rw [IsRoot.def,ht] at he
  simp only [fourRoots, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at he
  have hbt : b = t := by
    rcases he with hl | (((h|h)|h)|h)
    · exact (hlc hl).elim
    · exact (hab (by linarith)).elim
    · exact (had (by linarith)).elim
    · exact (hac (by linarith)).elim
    · linarith
  subst t
  have hfact : fourRoots a c d b = fourRoots a (a+(c-a)) (a+(d-a)) (a+(c-a)+(d-a)) := by
    congr 1 <;> linarith
  apply no_parallelogram a (c-a) (d-a) (sub_ne_zero.mpr (Ne.symm hac))
  rw [← hfact]
  constructor
  · apply splits_cancel_constant hlc
    rwa [← derivative_C_mul, ← ht]
  · apply splits_cancel_constant hlc
    rwa [← derivative_C_mul, ← derivative_C_mul, ← ht]

end Quartic

/-! ## AdditionalPrimes -/

namespace Quartic

/-- None of the three choices of a midpoint gives an arithmetic progression
modulo p, apart from the case in which both offsets vanish. -/
def allowedMidpoints {R : Type*} [CommRing R] (a b : R) : Prop :=
  (a = 0 ∧ b = 0) ∨ (b - 2*a) * (2*b - a) * (b+a) ≠ 0

private theorem unscale_midpoints {K : Type*} [Field K] (w a b : K) (hw : w ≠ 0)
    (h : allowedMidpoints (w*a) (w*b)) : allowedMidpoints a b := by
  rcases h with ⟨h₁,h₂⟩ | h
  · left
    exact ⟨(mul_eq_zero.mp h₁).resolve_left hw, (mul_eq_zero.mp h₂).resolve_left hw⟩
  · right
    have heq : (w*b - 2*(w*a)) * (2*(w*b) - w*a) * (w*b + w*a) =
        w^3 * ((b-2*a)*(2*b-a)*(b+a)) := by ring
    rw [heq] at h
    exact (mul_ne_zero_iff.mp h).2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem midpointTestNineteen : certificate 19 (fun a b _ => allowedMidpoints a b) := by
  intro a ha
  rcases ha with rfl | rfl <;> unfold allowedMidpoints <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem midpointTestTwentyNine : certificate 29 (fun a b _ => allowedMidpoints a b) := by
  intro a ha
  rcases ha with rfl | rfl <;> unfold allowedMidpoints <;> decide +kernel

private theorem ratio_of_local_tests {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (localTest : certificate p (fun a b _ => allowedMidpoints a b))
    (atInfinity : ∀ a b z : ZMod p, z^2 = a^2-a*b+b^2 → allowedMidpoints a b)
    (A B : ℤ) (r s t : ℚ) (hs : s ≠ 0)
    (h₁ : (fourRoots r (r + A*s) (r + B*s) t).derivative.Splits)
    (h₂ : (fourRoots r (r + A*s) (r + B*s) t).derivative.derivative.Splits) :
    allowedMidpoints (A : ZMod p) B := by
  let q := (t-r)/s
  let k : ℤ := q.den
  obtain ⟨h₁', h₂'⟩ := normalize_integer_pattern A B r s t hs h₁ h₂
  change (fourRoots 0 ((k*A : ℤ) : ℚ) ((k*B : ℤ) : ℚ) q.num).derivative.Splits at h₁'
  change (fourRoots 0 ((k*A : ℤ) : ℚ) ((k*B : ℤ) : ℚ) q.num).derivative.derivative.Splits at h₂'
  by_cases hk : (k : ZMod p) = 0
  · have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk
    have hn : (q.num : ZMod p) ≠ 0 := by
      intro hz
      exact not_dvd_num_of_dvd_den (by omega : 1 < p) q hdiv
        ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp hz)
    obtain ⟨z, hz⟩ := cluster_discriminant_square hp k A B q.num (by dsimp [k]; positivity) hdiv hn h₁' h₂'
    exact atInfinity _ _ _ hz
  · obtain ⟨u,d,e,hu,hd,he⟩ := integral_witnesses_at_root 0 (k*A) (k*B) q.num
      (by simpa using h₁') (by simpa using h₂')
    simp only [sub_zero] at hu hd he
    apply unscale_midpoints (k : ZMod p) A B hk
    simpa only [Int.cast_mul] using use_certificate p _ localTest
      (fun w a b _ hw h => unscale_midpoints w a b hw h) _ _ _ _ _ _ hu hd he

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- For each of 19 and 29, three rational roots with integer offsets A and B
cannot reduce to a nonconstant arithmetic progression in their own scale.
The fourth root is arbitrary, including when its denominator contains this prime. -/
theorem root_midpoints_nineteen_twentyNine (A B : ℤ) (r s t : ℚ) (hs : s ≠ 0)
    (h₁ : (fourRoots r (r + A*s) (r + B*s) t).derivative.Splits)
    (h₂ : (fourRoots r (r + A*s) (r + B*s) t).derivative.derivative.Splits) :
    allowedMidpoints (A : ZMod 19) B ∧ allowedMidpoints (A : ZMod 29) B := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  constructor
  · apply ratio_of_local_tests (by decide) midpointTestNineteen _ A B r s t hs h₁ h₂
    unfold allowedMidpoints
    decide +kernel
  · apply ratio_of_local_tests (by decide) midpointTestTwentyNine _ A B r s t hs h₁ h₂
    unfold allowedMidpoints
    decide +kernel

end Quartic

/-! ## Audit -/

#print axioms Quartic.translate_derivatives_split
#print axioms Quartic.integral_witnesses_at_root
#print axioms Quartic.root_patterns
#print axioms Quartic.dvd_differences_6517
#print axioms Quartic.primitive_noncollapse
#print axioms Quartic.dvd_differences_6517_of_rational_roots
#print axioms Quartic.exists_common_integer_scale
#print axioms Quartic.root_fourth_power_patterns
#print axioms Quartic.root_patterns_two_three
#print axioms Quartic.dvd_differences_2815344
#print axioms Quartic.splits_iff_criticalWitnesses
#print axioms Quartic.fourthRoot_mem_candidates_of_square
#print axioms Quartic.fourthRoot_mem_candidates
#print axioms Quartic.not_both_derivatives_split_of_le_twenty
#print axioms Quartic.cluster_discriminant_square
#print axioms Quartic.cluster_seven_discriminant_lift
#print axioms Quartic.three_root_norm_square
#print axioms Quartic.seven_dvd_ratio_product
#print axioms Quartic.no_three_in_progression
#print axioms Quartic.no_split_derivatives_with_progression_roots
#print axioms Quartic.root_midpoints_nineteen_twentyNine

#print axioms Quartic.root_pair_sums_unique
