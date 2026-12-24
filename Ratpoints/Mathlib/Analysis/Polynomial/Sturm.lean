/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Analysis.Polynomial.Sturm
public import Ratpoints.Mathlib.Algebra.Polynomial.Sturm.Sequence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Order
import Mathlib.FieldTheory.Perfect
import Ratpoints.Mathlib.Algebra.Polynomial.Eval.Coeff
import Ratpoints.Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Sturm's theorem on a half-open interval, and sign variations of positive multiples

Candidates for `Mathlib.Analysis.Polynomial.Sturm`, which has Sturm's theorem for the roots of a
real polynomial `p` in an open interval at whose ends `p` does not vanish
(`Polynomial.card_roots_Ioo_eq_sturmSignVariations_sub`).

* For a squarefree `p` the number of sign variations of the Sturm sequence of `p` and its derivative
  does not change from a point `x` to the points `y > x` close to it, a root `x` of `p` included:
  right of a root, `p` has the sign of its derivative. So the theorem holds for the roots in
  `(a, b]`, with no condition at the ends, by the open interval between points close to the right of
  `a` and of `b`.
* Lists of polynomials over an ordered field that are entrywise positive multiples
  (`Polynomial.PosAssoc`), such as a generalized Sturm sequence and the Sturm sequence of its first
  two entries, have the same sign variations at every point and at `±∞`.
* Far right, the sign variations of a list of nonzero polynomials at a point are those of their
  leading coefficients, and far left those of their leading coefficients, each times `(-1) ^ deg`.
* The image of a rational polynomial in an ordered field has at a rational point the sign of the
  value of the polynomial (`Polynomial.sign_eval_map_ratCastHom`), so that a remainder chain
  computed over `ℚ` has the signs of its image over `ℝ`.

## Main statements

* `Polynomial.sturmSignVariations_eval_eq_of_squarefree`: the sign variations right of a point.
* `Polynomial.card_roots_Ioc_eq_sturmSignVariations_sub`: Sturm's theorem on `(a, b]`.
* `Polynomial.signVariations_map_eval_eq_of_forall₂`,
  `Polynomial.signVariations_map_leadingCoeff_eq_of_forall₂`,
  `Polynomial.signVariations_map_neg_one_pow_mul_leadingCoeff_eq_of_forall₂`: the sign variations
  of positive multiples, at a point and at `±∞`.
* `Polynomial.eventually_atTop_signVariations`, `Polynomial.eventually_atBot_signVariations`: the
  sign variations far right and far left.
-/

@[expose] public section

open Filter

namespace Polynomial

section PosAssoc

variable {K : Type*} [Field K] [LinearOrder K]

/-- Lists of polynomials that are entrywise positive multiples have the same sign variations under
every map `g` to a linear order that keeps the signs of positive multiples, such as the evaluation
at a point and the leading coefficient. -/
theorem signVariations_map_eq_of_forall₂ {β : Type*} [Zero β] [LinearOrder β] {g : K[X] → β}
    (hg : ∀ p q, PosAssoc p q → SignType.sign (g q) = SignType.sign (g p)) {l l' : List K[X]}
    (h : List.Forall₂ PosAssoc l l') : (l'.map g).signVariations = (l.map g).signVariations := by
  refine List.signVariations_congr ?_
  induction h with
  | nil => rfl
  | cons hpq _ ih => simp only [List.map_cons, hg _ _ hpq, ih]

variable [IsStrictOrderedRing K]

theorem PosAssoc.sign_eval {p q : K[X]} (h : PosAssoc p q) (x : K) :
    SignType.sign (q.eval x) = SignType.sign (p.eval x) := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [eval_mul, eval_C, sign_mul, sign_pos hc, one_mul]

theorem PosAssoc.sign_leadingCoeff {p q : K[X]} (h : PosAssoc p q) :
    SignType.sign q.leadingCoeff = SignType.sign p.leadingCoeff := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [leadingCoeff_mul, leadingCoeff_C, sign_mul, sign_pos hc, one_mul]

/-- Lists of polynomials that are entrywise positive multiples have the same sign variations at
every point. -/
theorem signVariations_map_eval_eq_of_forall₂ {l l' : List K[X]} (h : List.Forall₂ PosAssoc l l')
    (x : K) : (l'.map (eval x)).signVariations = (l.map (eval x)).signVariations :=
  signVariations_map_eq_of_forall₂ (fun _ _ hpq ↦ hpq.sign_eval x) h

/-- Lists of polynomials that are entrywise positive multiples have the same sign variations of
their leading coefficients, the count at `+∞`. -/
theorem signVariations_map_leadingCoeff_eq_of_forall₂ {l l' : List K[X]}
    (h : List.Forall₂ PosAssoc l l') :
    (l'.map leadingCoeff).signVariations = (l.map leadingCoeff).signVariations :=
  signVariations_map_eq_of_forall₂ (fun _ _ hpq ↦ hpq.sign_leadingCoeff) h

/-- Lists of polynomials that are entrywise positive multiples have the same sign variations of
their leading coefficients times `(-1) ^ deg`, the count at `-∞`. -/
theorem signVariations_map_neg_one_pow_mul_leadingCoeff_eq_of_forall₂ {l l' : List K[X]}
    (h : List.Forall₂ PosAssoc l l') :
    (l'.map fun p ↦ (-1) ^ p.natDegree * p.leadingCoeff).signVariations =
      (l.map fun p ↦ (-1) ^ p.natDegree * p.leadingCoeff).signVariations :=
  signVariations_map_eq_of_forall₂ (fun _ _ hpq ↦ by
    rw [sign_mul, sign_mul, hpq.natDegree_eq, hpq.sign_leadingCoeff]) h

end PosAssoc

section AtInfinity

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Far right, the sign variations of a list of nonzero polynomials at a point are those of their
leading coefficients. -/
theorem eventually_atTop_signVariations {ps : List 𝕜[X]} (h : ∀ p ∈ ps, p ≠ 0) :
    ∀ᶠ x in atTop, (ps.map (eval x)).signVariations = (ps.map leadingCoeff).signVariations := by
  have hall : ∀ᶠ x in atTop, ∀ p ∈ ps, SignType.sign (p.eval x) = SignType.sign p.leadingCoeff :=
    (eventually_all_finite ps.finite_toSet).mpr fun p hp ↦ eventually_atTop_sign_eval (h p hp)
  filter_upwards [hall] with x hx
  refine List.signVariations_congr ?_
  simpa only [List.map_map, Function.comp_def] using List.map_congr_left hx

/-- Far left, the sign variations of a list of nonzero polynomials at a point are those of their
leading coefficients, each times `(-1) ^ deg`. -/
theorem eventually_atBot_signVariations {ps : List 𝕜[X]} (h : ∀ p ∈ ps, p ≠ 0) :
    ∀ᶠ x in atBot, (ps.map (eval x)).signVariations =
      (ps.map fun p ↦ (-1) ^ p.natDegree * p.leadingCoeff).signVariations := by
  have hall : ∀ᶠ x in atBot, ∀ p ∈ ps, SignType.sign (p.eval x) =
      SignType.sign ((-1) ^ p.natDegree * p.leadingCoeff) :=
    (eventually_all_finite ps.finite_toSet).mpr fun p hp ↦ eventually_atBot_sign_eval (h p hp)
  filter_upwards [hall] with x hx
  refine List.signVariations_congr ?_
  simpa only [List.map_map, Function.comp_def] using List.map_congr_left hx

end AtInfinity

/-! ### Sturm's theorem on a half-open interval -/

section HalfOpen

open List Set SignType Topology

/-- A real polynomial `p` with a root at `x` has the sign of its derivative at every `y > x` such
that the derivative has no root in `[x, y]`. -/
theorem sign_eval_eq_sign_eval_derivative {p : ℝ[X]} {x y : ℝ} (hxy : x < y) (hx : p.eval x = 0)
    (h : ∀ z ∈ Icc x y, (derivative p).eval z ≠ 0) :
    sign (p.eval y) = sign ((derivative p).eval y) := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (p.eval ·) hxy p.continuousOn p.differentiableOn
  rw [p.deriv, hx, sub_zero, eq_div_iff (sub_pos.2 hxy).ne'] at he
  rw [← he, sign_mul, sign_pos (sub_pos.2 hxy), mul_one]
  refine sign_eval_eq_of_forall_ne_zero fun z hz ↦ h z ?_
  rw [uIcc_of_le hc.2.le] at hz
  exact ⟨hc.1.le.trans hz.1, hz.2⟩

/-- The number of sign variations of the Sturm sequence of a squarefree real polynomial `p` and its
derivative at `x` is that at every `y > x` such that no entry has a root in `(x, y]`; `p` may
vanish at `x`. -/
theorem sturmSignVariations_eval_eq_of_squarefree {p : ℝ[X]} (hp : Squarefree p) {x y : ℝ}
    (hxy : x < y) (h : ∀ s ∈ sturmSeq p (derivative p), ∀ z ∈ Ioc x y, s.eval z ≠ 0) :
    sturmSignVariations p (derivative p) (sign ∘ eval x) =
      sturmSignVariations p (derivative p) (sign ∘ eval y) := by
  have hz {s : ℝ[X]} (hs : s ∈ sturmSeq p (derivative p)) (hsx : s.eval x ≠ 0) (z : ℝ)
      (hz : z ∈ Icc x y) : s.eval z ≠ 0 :=
    hz.1.eq_or_lt.elim (fun he ↦ he ▸ hsx) fun hxz ↦ h s hs z ⟨hxz, hz.2⟩
  have hsign (s : ℝ[X]) (hs : s ∈ sturmSeq p (derivative p)) (hsx : s.eval x ≠ 0) :
      sign (s.eval x) = sign (s.eval y) :=
    sign_eval_eq_of_forall_ne_zero <| by simpa [uIcc_of_le hxy.le] using hz hs hsx
  by_cases hpx : p.eval x = 0
  · have hdx : (derivative p).eval x ≠ 0 :=
      (PerfectField.separable_iff_squarefree.2 hp).eval₂_derivative_ne_zero (.id ℝ) hpx
    have hd0 : derivative p ≠ 0 := fun h0 ↦ hdx (by simp [h0])
    rw [sturmSeq_cons hp.ne_zero] at h hsign hz
    have hd := mem_cons_of_mem p (mem_sturmSeq_self (q := -p % derivative p) hd0)
    have key := signVariations_sturmSeq_congr hdx
      (fun s hs ↦ h s (.tail _ hs) y ⟨hxy, le_rfl⟩) fun s hs ↦ hsign s (.tail _ hs)
    rw [sturmSignVariations, sturmSignVariations] at key
    rw [sturmSignVariations, sturmSignVariations, sturmSeq_cons hp.ne_zero, map_cons, map_cons,
      Function.comp_apply, hpx, sign_zero, signVariations_zero_cons, key, sturmSeq_cons hd0]
    simp [signVariations_cons_cons_of_ne_zero, h _ hd y ⟨hxy, le_rfl⟩,
      sign_eval_eq_sign_eval_derivative hxy hpx (hz hd hdx)]
  · exact signVariations_sturmSeq_congr hpx (fun s hs ↦ h s hs y ⟨hxy, le_rfl⟩) hsign

/-- To the right of every `x` and below every `b > x` there is a `y` such that no entry of the
Sturm sequence of `p` and `q` has a root in `(x, y]`. -/
theorem exists_forall_mem_sturmSeq_eval_ne_zero (p q : ℝ[X]) {x b : ℝ} (hxb : x < b) :
    ∃ y ∈ Ioo x b, ∀ s ∈ sturmSeq p q, ∀ z ∈ Ioc x y, s.eval z ≠ 0 := by
  have hprod : (sturmSeq p q).prod ≠ 0 := List.prod_ne_zero (zero_notMem_sturmSeq p q)
  obtain ⟨y, hxy, hy⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (Filter.inter_mem (Ioo_mem_nhdsGT hxb)
    ((eventually_eval_ne_zero_codiscrete hprod).filter_mono
      ((nhdsGT_le_nhdsNE x).trans (nhdsNE_le_codiscrete x))))
  exact ⟨y, (hy ⟨hxy, le_rfl⟩).1, fun s hs z hz h ↦
    (hy hz).2 (eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_prod hs) h)⟩

/-- **Sturm's theorem** on a half-open interval: for a squarefree real polynomial `p` and `a ≤ b`,
the number of roots of `p` in `(a, b]` is the number of sign variations of the Sturm sequence of
`p` and its derivative at `a` minus the number at `b`. In contrast to
`Polynomial.card_roots_Ioo_eq_sturmSignVariations_sub`, `p` may vanish at `a` and at `b`. -/
theorem card_roots_Ioc_eq_sturmSignVariations_sub {p : ℝ[X]} (hp : Squarefree p) {a b : ℝ}
    (hab : a ≤ b) :
    ({x ∈ p.roots.toFinset | x ∈ Ioc a b}.card : ℤ) =
      sturmSignVariations p (derivative p) (sign ∘ eval a) -
        sturmSignVariations p (derivative p) (sign ∘ eval b) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨a', ha', ha⟩ := exists_forall_mem_sturmSeq_eval_ne_zero p (derivative p) hab
  obtain ⟨b', hb', hb⟩ := exists_forall_mem_sturmSeq_eval_ne_zero p (derivative p) (lt_add_one b)
  have hpm := mem_sturmSeq_self (q := derivative p) hp.ne_zero
  rw [sturmSignVariations_eval_eq_of_squarefree hp ha'.1 ha,
    sturmSignVariations_eval_eq_of_squarefree hp hb'.1 hb,
    ← card_roots_Ioo_eq_sturmSignVariations_sub (ha'.2.trans hb'.1)
      (ha p hpm a' ⟨ha'.1, le_rfl⟩) (hb p hpm b' ⟨hb'.1, le_rfl⟩)]
  refine congr(Finset.card $(Finset.filter_congr fun x hx ↦ ?_))
  have hx0 : p.eval x = 0 := (mem_roots'.1 (Multiset.mem_toFinset.1 hx)).2
  refine ⟨fun h ↦ ⟨not_le.1 fun h' ↦ ha p hpm x ⟨h.1, h'⟩ hx0, h.2.trans_lt hb'.1⟩,
    fun h ↦ ⟨ha'.1.trans h.1, not_lt.1 fun h' ↦ hb p hpm x ⟨h', h.2.le⟩ hx0⟩⟩

end HalfOpen

/-- The sign of the value of the image of a rational polynomial in an ordered field at a rational
point is the sign of the value of the polynomial. -/
theorem sign_eval_map_ratCastHom {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : ℚ[X]) (q : ℚ) :
    SignType.sign ((p.map (Rat.castHom K)).eval (q : K)) = SignType.sign (p.eval q) := by
  rw [eval_ratCast_map]
  simp only [sign_apply, Rat.coe_castHom, Rat.cast_id, Rat.cast_pos, Rat.cast_lt_zero]

end Polynomial

end
