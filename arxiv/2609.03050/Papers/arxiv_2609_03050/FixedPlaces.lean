module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhuang, "An upper bound for an
   exceptional automorphism group", arXiv:2609.03050, https://arxiv.org/abs/2609.03050. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
public import TauCeti.FieldTheory.FunctionField.Different.Radical
public import Papers.arxiv_2609_03050.BiquadraticCover

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Fixed Points of Involutions in $V$

This module formalizes Lemma 2.3 (Section 2) of Zhuang's paper:
- `fixedPlaces_tau` and `ncard_fixedPlaces_tau`: $\tau$ fixes precisely the four totally ramified
  places $P_0, P_\infty, P_\alpha, P_{-\alpha}$ ($|\mathrm{Fix}(\tau)| = 4$).
- `fixedPlaces_rho` and `ncard_fixedPlaces_rho`: $\rho$ fixes precisely the $2n$ places above
  $x = 1$ ($|\mathrm{Fix}(\rho)| = 2n$).
- `fixedPlaces_tau_mul_rho` and `ncard_fixedPlaces_tau_mul_rho`: $\tau\rho$ fixes precisely the
  $2n$ places above $x = -1$ ($|\mathrm{Fix}(\tau\rho)| = 2n$).

## Source correspondence

- Section 2, Lemma 2.3 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:117-127`):
  `fixedPlaces_tau`, `ncard_fixedPlaces_tau`, `fixedPlaces_rho`, `ncard_fixedPlaces_rho`,
  `fixedPlaces_tau_mul_rho`, `ncard_fixedPlaces_tau_mul_rho`.
-/

public section

open Polynomial
open scoped IntermediateField Pointwise

namespace Papers.arxiv_2609_03050

open TauCeti

/-! ### Lemma 2.3: Fixed Points of $\tau$, $\rho$, and $\tau\rho$ -/

section FixedPoints

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
variable {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n)
variable {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
variable (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n))

omit [IsAlgClosed k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
  [FiniteDimensional (RatFunc k) K] in
private theorem ord_multiset_prod {P : Place k K} (s : Multiset K) (hprod : s.prod ≠ 0) :
    P.ord s.prod = (s.map P.ord).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons] at hprod
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha : a ≠ 0 := left_ne_zero_of_mul hprod
    have hs : s.prod ≠ 0 := right_ne_zero_of_mul hprod
    rw [P.ord_mul ha hs, ih hs]

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K] in
/-- Helper: over an algebraically closed field `k`, `y ^ N - c ^ N` factors into linear terms
`y - ζ * c` where `ζ ^ N = 1`, so `P.ord (y ^ N - c ^ N) > 0` implies `P.ord (y - ζ * c) > 0`
for some `N`-th root of unity `ζ`. -/
private theorem exists_root_of_unity_ord_sub_pos {N : ℕ} (hN : 0 < N) {c : k} (hc : c ≠ 0)
    (P : Place k K) (hord : 0 < P.ord (y ^ N - algebraMap k K (c ^ N))) :
    ∃ ζ : k, ζ ^ N = 1 ∧ 0 < P.ord (y - algebraMap k K (ζ * c)) := by
  classical
  let f : k[X] := X ^ N - C (c ^ N)
  have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN (c ^ N)
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C (c ^ N) hN.ne'
  have hf_splits : f.Splits := IsAlgClosed.splits f
  have hprod : (f.roots.map fun a : k ↦ y - algebraMap k K a).prod =
      y ^ N - algebraMap k K (c ^ N) := by
    have heq := hf_splits.eq_prod_roots_of_monic hf_monic
    have haev := congrArg (Polynomial.aeval y) heq
    simp only [f, map_sub, aeval_X_pow, aeval_C, map_multiset_prod,
      Multiset.map_map, Function.comp_def, aeval_X] at haev
    exact haev.symm
  have hprod_ne : (f.roots.map fun a : k ↦ y - algebraMap k K a).prod ≠ 0 := by
    rw [hprod]
    intro h0
    rw [h0, Place.ord_zero] at hord
    omega
  rw [← hprod, ord_multiset_prod _ hprod_ne, Multiset.map_map] at hord
  by_contra hall
  push Not at hall
  have hsum_nonpos : ∀ s : Multiset k, (∀ a ∈ s, P.ord (y - algebraMap k K a) ≤ 0) →
      (s.map fun a : k ↦ P.ord (y - algebraMap k K a)).sum ≤ 0 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have h1 : P.ord (y - algebraMap k K a) ≤ 0 := hs a (Multiset.mem_cons_self a s)
      have h2 := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
      omega
  have hle := hsum_nonpos f.roots fun a ha ↦ by
    have haroot : a ^ N = c ^ N := by
      rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def] at ha
      simp only [f, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha
      exact ha
    have hζ : (a / c) ^ N = 1 := by
      rw [div_pow, haroot, div_self (pow_ne_zero N hc)]
    have hmul : (a / c) * c = a := div_mul_cancel₀ a hc
    have hle0 := hall (a / c) hζ
    rwa [hmul] at hle0
  have hle' : (f.roots.map (P.ord ∘ fun a : k ↦ y - algebraMap k K a)).sum ≤ 0 := hle
  omega

omit [IsAlgClosed k] in
include hn6 hy in
/-- Helper: if `P : Place k K` restricts to `X = r` on `RatFunc k`, then
`0 < P.ord (y ^ (2 * n) - algebraMap k K (r ^ (n - 1) * (r ^ 2 + 1)))`. -/
private theorem ord_y_pow_sub_eval_pos_of_restrict_eq_adicSub (r : k) {P : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C r)) :
    0 < P.ord (y ^ (2 * n) - algebraMap k K (r ^ (n - 1) * (r ^ 2 + 1))) := by
  let c : k := r ^ (n - 1) * (r ^ 2 + 1)
  let g : k[X] := X ^ (n - 1) * (X ^ 2 + 1) - C c
  have hg_root : g.IsRoot r := by simp [g, c]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hg_root
  have hc_map : algebraMap k K c = algebraMap (RatFunc k) K (RatFunc.C c) := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) K c, RatFunc.algebraMap_eq_C]
  have hval : y ^ (2 * n) - algebraMap k K c =
      algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) g) := by
    rw [hy, curveRHS_eq_algebraMap, hc_map]
    simp [g, RatFunc.algebraMap_X]
  have hg_ne : g ≠ 0 := by
    intro h0
    have hdeg0 : g.natDegree = 0 := by rw [h0, natDegree_zero]
    have h1 : (X ^ (n - 1) * (X ^ 2 + 1) : k[X]).natDegree = n + 1 := by
      have hX1 : (X ^ 2 + 1 : k[X]) ≠ 0 := by
        intro h; have := congrArg (eval 0) h; simp at this
      rw [natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hX1, natDegree_X_pow,
        ← C_1, natDegree_add_C, natDegree_X_pow]
      omega
    have h2 : (C c : k[X]).natDegree = 0 := natDegree_C c
    have hlt : (C c : k[X]).natDegree < (X ^ (n - 1) * (X ^ 2 + 1) : k[X]).natDegree := by
      omega
    have hdeg_eq : g.natDegree = (X ^ (n - 1) * (X ^ 2 + 1) : k[X]).natDegree :=
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
    omega
  rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hP,
    Place.ord_adicOfIrreducible_algebraMap, hq]
  have hmul_pos : 0 < (Place.ramificationIdx (RatFunc k) P : ℤ) :=
    Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
  refine mul_pos hmul_pos ?_
  norm_cast
  have hfinm : FiniteMultiplicity (X - C r) g :=
    FiniteMultiplicity.of_not_isUnit (Polynomial.irreducible_X_sub_C r).prime.not_isUnit hg_ne
  have hfin_self : FiniteMultiplicity (X - C r) (X - C r) :=
    FiniteMultiplicity.of_not_isUnit (Polynomial.irreducible_X_sub_C r).prime.not_isUnit
      (Polynomial.X_sub_C_ne_zero r)
  rw [multiplicity_mul (Polynomial.irreducible_X_sub_C r).prime (hq ▸ hfinm),
    multiplicity_self hfin_self]
  omega

include hn_even hn6 hgen hy in
/-- **Lemma 2.3 (part 1)**: the fixed points of $\tau$ are precisely
$P_0, P_\infty, P_\alpha, P_{-\alpha}$. -/
theorem fixedPlaces_tau (hchar : ((2 * n : ℕ) : k) ≠ 0) (h2 : (2 : k) ≠ 0) {α : k}
    (hα : α ^ 2 = -1) :
    {P : Place k K | (tauAut hn_even hn6 hgen hy).restrictScalars k • P = P} =
      {placeZero hn_even hn6 hgen hy, placeInfty hn_even hn6 hgen hy,
        placeAlpha hn_even hn6 hgen hy h2 hα,
        placeAlpha hn_even hn6 hgen hy h2 (by linear_combination hα : (-α) ^ 2 = -1)} := by
  let τ := tauAut hn_even hn6 hgen hy
  have hτ_res (P : Place k K) :
      (τ.restrictScalars k • P).restrict k (RatFunc k) = P.restrict k (RatFunc k) := by
    rw [Place.restrict_eq_iff_forall_ord_pos]
    intro r hr
    rw [Place.ord_smul]
    have hinv : (τ.restrictScalars k).symm (algebraMap (RatFunc k) K r) =
        algebraMap (RatFunc k) K r := by
      apply (τ.restrictScalars k).injective
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply]
      exact (tauAut_apply_ratFunc hn_even hn6 hgen hy r).symm
    rw [hinv, Place.ord_algebraMap_restrict k (RatFunc k)]
    have hram : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
      Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
    nlinarith
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hfix
    by_contra hnot
    simp only [not_or] at hnot
    rcases hnot with ⟨h0, hinf, hα1, hα2⟩
    have hQ0 : P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k)) :=
      fun h ↦ h0 (eq_placeZero_of_restrict hn_even hn6 hgen hy h)
    have hQinf : P.restrict k (RatFunc k) ≠ Place.infty k :=
      fun h ↦ hinf (eq_placeInfty_of_restrict hn_even hn6 hgen hy h)
    have hQα : P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X_sub_C α) :=
      fun h ↦ hα1 (eq_placeAlpha_of_restrict hn_even hn6 hgen hy h2 hα h)
    have hQmα : P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X_sub_C (-α)) :=
      fun h ↦ hα2 (eq_placeAlpha_of_restrict hn_even hn6 hgen hy h2 _ h)
    obtain ⟨o, ho⟩ := (ratFuncPlaceEquiv (k := k)).surjective (P.restrict k (RatFunc k))
    rcases o with _ | r
    · rw [ratFuncPlaceEquiv_none] at ho
      exact hQinf ho.symm
    · rw [ratFuncPlaceEquiv_some] at ho
      have hr0 : r ≠ 0 := by
        rintro rfl
        have hadic0 : Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)) =
            Place.adicOfIrreducible (irreducible_X (R := k)) := by
          congr 1
          simp
        exact hQ0 (ho.symm.trans hadic0)
      have hrα : r ≠ α := fun h ↦ hQα (by subst h; exact ho.symm)
      have hrmα : r ≠ -α := fun h ↦ hQmα (by subst h; exact ho.symm)
      have hr2_1 : r ^ 2 + 1 ≠ 0 := by
        intro h
        have hdiff : (r - α) * (r - (-α)) = 0 := by
          calc
            (r - α) * (r - (-α)) = r ^ 2 - α ^ 2 := by ring
            _ = r ^ 2 + 1 := by rw [hα]; ring
            _ = 0 := h
        rcases mul_eq_zero.mp hdiff with h1 | h2'
        · exact hrα (sub_eq_zero.mp h1)
        · exact hrmα (sub_eq_zero.mp h2')
      have hval_ne : r ^ (n - 1) * (r ^ 2 + 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hr0) hr2_1
      obtain ⟨c, hc⟩ := exists_pow_eq hchar (r ^ (n - 1) * (r ^ 2 + 1))
      have hc0 : c ≠ 0 := fun h ↦ hval_ne (by rw [← hc, h, zero_pow (by omega)])
      have hord_pos := ord_y_pow_sub_eval_pos_of_restrict_eq_adicSub hn6 hy r ho.symm
      rw [← hc] at hord_pos
      obtain ⟨ζ, hζ, hord1⟩ := exists_root_of_unity_ord_sub_pos (by omega) hc0 P hord_pos
      have hζ0 : ζ ≠ 0 := fun h ↦ one_ne_zero (by rw [← hζ, h, zero_pow (by omega)])
      have hord2 : 0 < P.ord (-y - algebraMap k K (ζ * c)) := by
        have hsmul : (τ.restrictScalars k • P).ord (τ (y - algebraMap k K (ζ * c))) =
            P.ord (y - algebraMap k K (ζ * c)) := by
          rw [Place.ord_smul]
          congr 1
          exact (τ.restrictScalars k).symm_apply_apply _
        rw [hfix, map_sub, tauAut_apply_y, τ.commutes] at hsmul
        linarith
      have hsum : (y - algebraMap k K (ζ * c)) + (-y - algebraMap k K (ζ * c)) =
          algebraMap k K (-2 * ζ * c) := by
        have h1 : algebraMap k K (-2 * ζ * c) = -(2 * algebraMap k K (ζ * c)) := by
          rw [show (-2 * ζ * c : k) = -(2 * (ζ * c)) by ring, map_neg, map_mul, map_ofNat]
        rw [h1]
        ring
      have hne_const : -2 * ζ * c ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hζ0) hc0
      have hne_sum : (y - algebraMap k K (ζ * c)) + (-y - algebraMap k K (ζ * c)) ≠ 0 := by
        rw [hsum, ne_eq, map_eq_zero]
        exact hne_const
      have hmin := P.min_ord_le_ord_add hne_sum
      rw [hsum, Place.ord_algebraMap] at hmin
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact eq_placeZero_of_restrict hn_even hn6 hgen hy
        ((hτ_res _).trans (restrict_placeZero ..))
    · exact eq_placeInfty_of_restrict hn_even hn6 hgen hy
        ((hτ_res _).trans (restrict_placeInfty ..))
    · exact eq_placeAlpha_of_restrict hn_even hn6 hgen hy h2 hα
        ((hτ_res _).trans (restrict_placeAlpha ..))
    · exact eq_placeAlpha_of_restrict hn_even hn6 hgen hy h2 _
        ((hτ_res _).trans (restrict_placeAlpha ..))

include hn_even hn6 hgen hy in
theorem ncard_fixedPlaces_tau (hchar : ((2 * n : ℕ) : k) ≠ 0) (h2 : (2 : k) ≠ 0)
    {α : k} (hα : α ^ 2 = -1) :
    {P : Place k K | (tauAut hn_even hn6 hgen hy).restrictScalars k • P = P}.ncard = 4 := by
  classical
  rw [fixedPlaces_tau hn_even hn6 hgen hy hchar h2 hα]
  obtain ⟨h0inf, h0α, h0mα, hinfα, hinfmα, hαmα⟩ :=
    ramifiedPlaces_pairwise_ne hn_even hn6 hgen hy h2 hα
  rw [Set.ncard_insert_of_notMem (by simp [h0inf, h0α, h0mα]) (by simp),
    Set.ncard_insert_of_notMem (by simp [hinfα, hinfmα]) (by simp),
    Set.ncard_insert_of_notMem (by simp [hαmα]) (by simp),
    Set.ncard_singleton]

include hgen hy in
/-- Helper: a place `P` above `x = 1` or `x = -1` is unramified over `RatFunc k`. -/
private theorem ramificationIdx_eq_one_of_restrict_one_or_neg_one (hchar : ((2 * n : ℕ) : k) ≠ 0)
    (h2 : (2 : k) ≠ 0) {r : k}
    (hr : r = 1 ∨ r = -1) {P : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C r)) :
    Place.ramificationIdx (RatFunc k) P = 1 := by
  have := isSeparable_ratFunc hchar hgen hy
  refine Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord
    (k := k) (k' := k) (F := RatFunc k) (F' := K) (P' := P) hgen hy hchar ?_
  rw [hP]
  obtain ⟨α, hα⟩ := exists_pow_eq (by norm_num [h2] : ((2 : ℕ) : k) ≠ 0) (-1 : k)
  have hrα : r ≠ α := by
    rintro rfl
    rcases hr with h1 | hm1
    · rw [h1, one_pow] at hα
      exact h2 (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp hα])
    · rw [hm1, neg_one_sq] at hα
      exact h2 (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp hα])
  have hrmα : r ≠ -α := by
    intro h
    have hα_neg : α = -r := by rw [h, neg_neg]
    subst hα_neg
    rcases hr with h1 | hm1
    · rw [h1, neg_one_sq] at hα
      exact h2 (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp hα])
    · rw [hm1, neg_neg, one_pow] at hα
      exact h2 (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp hα])
  have hQ0 : Place.adicOfIrreducible (irreducible_X_sub_C r) ≠
      Place.adicOfIrreducible (irreducible_X (R := k)) := fun h ↦ by
    have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C r)
      Polynomial.monic_X ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h))
    have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
    simp [hr0] at this
  rw [ord_curveRHS_eq_zero_of_ne hα hQ0 (Place.adicOfIrreducible_ne_infty _)
    (fun h ↦ hrα (Place.adicOfIrreducible_X_sub_C_injective h))
    (fun h ↦ hrmα (Place.adicOfIrreducible_X_sub_C_injective h))]
  exact dvd_zero _

include hn6 hgen hy in
/-- Helper: if `P` lies above `X = 1`, then `P.ord (y ^ (2 * n) - 2) = 1`. -/
private theorem ord_y_pow_sub_two_eq_one_of_restrict_one (hchar : ((2 * n : ℕ) : k) ≠ 0)
    (h2 : (2 : k) ≠ 0) {P : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (1 : k))) :
    P.ord (y ^ (2 * n) - algebraMap k K 2) = 1 := by
  have hram : Place.ramificationIdx (RatFunc k) P = 1 :=
    ramificationIdx_eq_one_of_restrict_one_or_neg_one hgen hy hchar h2 (Or.inl rfl) hP
  let g : k[X] := X ^ (n - 1) * (X ^ 2 + 1) - C 2
  have hg_root : g.IsRoot 1 := by simp [g]; norm_num
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hg_root
  have hnotdvd : ¬ (X - C (1 : k)) ∣ q := by
    rw [Polynomial.dvd_iff_isRoot]
    intro hq1
    have hder := congrArg (fun p : k[X] ↦ (Polynomial.derivative p).eval 1) hq
    have hlhs : (Polynomial.derivative g).eval 1 = ((2 * n : ℕ) : k) := by
      have hderiv : Polynomial.derivative g =
          C ((n - 1 : ℕ) : k) * X ^ (n - 2) * (X ^ 2 + 1) +
            X ^ (n - 1) * (C (2 : k) * X) := by
        have hsub2 : n - 1 - 1 = n - 2 := by omega
        simp only [g, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_X_pow, Polynomial.derivative_add, Polynomial.derivative_one,
          Polynomial.derivative_C, add_zero, sub_zero, hsub2]
        ring_nf
      rw [hderiv]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, one_pow, mul_one]
      have hn1 : ((n - 1 : ℕ) : k) + 1 = (n : k) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      push_cast
      linear_combination (2 : k) * hn1
    have hrhs : (Polynomial.derivative ((X - C (1 : k)) * q)).eval 1 = 0 := by
      have hq0 : q.eval 1 = 0 := hq1
      simp [Polynomial.derivative_mul, hq0]
    rw [hlhs, hrhs] at hder
    exact hchar hder
  have hc_map : algebraMap k K (2 : k) = algebraMap (RatFunc k) K (RatFunc.C 2) := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) K 2, RatFunc.algebraMap_eq_C]
  have hval : y ^ (2 * n) - algebraMap k K 2 =
      algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) g) := by
    rw [hy, curveRHS_eq_algebraMap, hc_map]
    simp [g, RatFunc.algebraMap_X]
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, eq_comm, mul_eq_zero] at hq
    rcases hq with h1 | rfl
    · exact Polynomial.X_sub_C_ne_zero 1 h1
    · exact hnotdvd (dvd_zero _)
  have hfinm : FiniteMultiplicity (X - C (1 : k)) g :=
    FiniteMultiplicity.of_not_isUnit (Polynomial.irreducible_X_sub_C 1).prime.not_isUnit hg_ne
  have hfin_self : FiniteMultiplicity (X - C (1 : k)) (X - C (1 : k)) :=
    FiniteMultiplicity.of_not_isUnit (Polynomial.irreducible_X_sub_C 1).prime.not_isUnit
      (Polynomial.X_sub_C_ne_zero 1)
  rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hP, hram, Nat.cast_one, one_mul,
    Place.ord_adicOfIrreducible_algebraMap, hq]
  norm_cast
  rw [multiplicity_mul (Polynomial.irreducible_X_sub_C 1).prime (hq ▸ hfinm),
    multiplicity_self hfin_self, multiplicity_eq_zero_of_not_dvd hnotdvd, add_zero]

include hn_even hn6 hgen hy in
/-- Helper: if `P` lies above `X = -1`, then `P.ord (y ^ (2 * n) + 2) = 1`. -/
private theorem ord_y_pow_add_two_eq_one_of_restrict_neg_one (hchar : ((2 * n : ℕ) : k) ≠ 0)
    (h2 : (2 : k) ≠ 0) {P : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k))) :
    P.ord (y ^ (2 * n) - algebraMap k K (-2)) = 1 := by
  have hram : Place.ramificationIdx (RatFunc k) P = 1 :=
    ramificationIdx_eq_one_of_restrict_one_or_neg_one hgen hy hchar h2 (Or.inr rfl) hP
  let g : k[X] := X ^ (n - 1) * (X ^ 2 + 1) - C (-2)
  have hodd1 : Odd (n - 1) := by
    obtain ⟨m, hm⟩ := hn_even
    refine ⟨m - 1, by omega⟩
  have hg_root : g.IsRoot (-1) := by
    simp only [g, Polynomial.IsRoot.def, eval_sub, eval_mul, eval_pow, eval_X, eval_add, eval_one,
      eval_C, hodd1.neg_one_pow, neg_sq]
    ring
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hg_root
  have hnotdvd : ¬ (X - C (-1 : k)) ∣ q := by
    rw [Polynomial.dvd_iff_isRoot]
    intro hq1
    have hder := congrArg (fun p : k[X] ↦ (Polynomial.derivative p).eval (-1)) hq
    have hlhs : (Polynomial.derivative g).eval (-1) = ((2 * n : ℕ) : k) := by
      have hderiv : Polynomial.derivative g =
          C ((n - 1 : ℕ) : k) * X ^ (n - 2) * (X ^ 2 + 1) +
            X ^ (n - 1) * (C (2 : k) * X) := by
        have hsub2 : n - 1 - 1 = n - 2 := by omega
        simp only [g, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_X_pow, Polynomial.derivative_add, Polynomial.derivative_one,
          Polynomial.derivative_C, add_zero, sub_zero, hsub2]
        ring_nf
      rw [hderiv]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, neg_sq, eval_one]
      rw [Even.neg_one_pow (by obtain ⟨m, hm⟩ := hn_even; exact ⟨m - 1, by omega⟩),
        hodd1.neg_one_pow]
      have hn1 : ((n - 1 : ℕ) : k) + 1 = (n : k) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      push_cast
      linear_combination (2 : k) * hn1
    have hrhs : (Polynomial.derivative ((X - C (-1 : k)) * q)).eval (-1) = 0 := by
      have hq0 : q.eval (-1) = 0 := hq1
      simp [Polynomial.derivative_mul, hq0]
    rw [hlhs, hrhs] at hder
    exact hchar hder
  have hc_map : algebraMap k K (-2 : k) = algebraMap (RatFunc k) K (RatFunc.C (-2)) := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) K (-2), RatFunc.algebraMap_eq_C]
  have hval : y ^ (2 * n) - algebraMap k K (-2) =
      algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) g) := by
    rw [hy, curveRHS_eq_algebraMap, hc_map]
    simp [g, RatFunc.algebraMap_X]
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, eq_comm, mul_eq_zero] at hq
    rcases hq with h1 | rfl
    · exact Polynomial.X_sub_C_ne_zero (-1) h1
    · exact hnotdvd (dvd_zero _)
  have hfinm : FiniteMultiplicity (X - C (-1 : k)) g :=
    FiniteMultiplicity.of_not_isUnit (Polynomial.irreducible_X_sub_C (-1)).prime.not_isUnit hg_ne
  have hfin_self : FiniteMultiplicity (X - C (-1 : k)) (X - C (-1 : k)) :=
    FiniteMultiplicity.of_not_isUnit (Polynomial.irreducible_X_sub_C (-1)).prime.not_isUnit
      (Polynomial.X_sub_C_ne_zero (-1))
  rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hP, hram, Nat.cast_one, one_mul,
    Place.ord_adicOfIrreducible_algebraMap]
  norm_cast
  have hmult : multiplicity (X - C (-1 : k)) g = 1 := by
    rw [hq, multiplicity_mul (Polynomial.irreducible_X_sub_C (-1)).prime (hq ▸ hfinm),
      multiplicity_self hfin_self, multiplicity_eq_zero_of_not_dvd hnotdvd, add_zero]
  norm_cast at hmult

include hn_even hn6 hgen hy in
/-- Helper: the fibre of `Place k K → Place k (RatFunc k)` above an unramified place `X = r`
has cardinality `2 * n`. -/
private theorem ncard_fibre_ratFunc_eq_two_mul (r : k)
    (hram : ∀ P : Place k K,
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C r) →
        Place.ramificationIdx (RatFunc k) P = 1) :
    {P : Place k K |
        P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C r)}.ncard =
      2 * n := by
  classical
  let Pr := Place.adicOfIrreducible (irreducible_X_sub_C r)
  have hfin := Place.finite_setOf_restrict_eq (k' := k) (F' := K) k (RatFunc k) Pr
  let s : Finset (Place k K) := hfin.toFinset
  have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    (k := k) (k' := k) (F := RatFunc k) (F' := K)
    (IsFunctionField.ratFunc k) Pr (s := s) fun Q ↦ by
      simp [s]
  have hsum : ∑ Q ∈ s, Place.ramificationIdx (RatFunc k) Q * Place.relativeDegree k (RatFunc k) Q =
      s.card := by
    have hconst : ∀ Q ∈ s,
        Place.ramificationIdx (RatFunc k) Q * Place.relativeDegree k (RatFunc k) Q = 1 := by
      intro Q hQ
      have hQ_res : Q.restrict k (RatFunc k) = Pr := by simpa [s] using hQ
      have hrel : Place.relativeDegree k (RatFunc k) Q = 1 := by
        have hdegQ : Q.degree = 1 :=
          Place.degree_eq_one_of_isAlgClosed_of_isFunctionField Q
            (isFunctionField_curve (k := k) (K := K))
        have hdeg_eq := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) Q
        rw [hdegQ] at hdeg_eq
        exact Nat.eq_one_of_mul_eq_one_left hdeg_eq.symm
      rw [hram Q hQ_res, hrel, mul_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum, finrank_ratFunc_eq hn_even (by omega) hgen hy] at hfund
  have hset_eq : {P : Place k K | P.restrict k (RatFunc k) = Pr} = (s : Set (Place k K)) := by
    ext Q
    simp [s]
  rw [hset_eq, Set.ncard_coe_finset]
  exact hfund

include hn_even hn6 hgen hy in
/-- Helper: for any `r : k` where `P_r` is unramified in `K / RatFunc k` and `w : k` with
`w ≠ 0` and `P.ord (y ^ (2 * n) - w ^ (2 * n)) = 1` for every `P` above `P_r`, two places
`P, P'` above `P_r` with `0 < P.ord (y - w)` and `0 < P'.ord (y - w)` must be equal. -/
private theorem eq_of_restrict_eq_of_ord_y_sub_pos (hchar : ((2 * n : ℕ) : k) ≠ 0)
    {r w : k} (hw : w ≠ 0) {P P' : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C r))
    (hP' : P'.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C r))
    (hram : Place.ramificationIdx (RatFunc k) P = 1)
    (hord1 : 0 < P.ord (y - algebraMap k K w))
    (hord2 : 0 < P'.ord (y - algebraMap k K w))
    (hsum1 : P.ord (y ^ (2 * n) - algebraMap k K (w ^ (2 * n))) = 1) :
    P = P' := by
  classical
  by_contra hne
  let Pr := Place.adicOfIrreducible (irreducible_X_sub_C r)
  let Fib : Set (Place k K) := {Q : Place k K | Q.restrict k (RatFunc k) = Pr}
  let Sc : Set k := {u : k | u ^ (2 * n) = w ^ (2 * n)}
  have hFib_fin : Fib.Finite := Place.finite_setOf_restrict_eq (k' := k) (F' := K) k (RatFunc k) Pr
  have hSc := finite_and_ncard_setOf_pow_eq (k := k) (N := 2 * n) hchar (pow_ne_zero (2 * n) hw)
  have hw_map : algebraMap k K (w ^ (2 * n)) =
      algebraMap (RatFunc k) K (RatFunc.C (w ^ (2 * n))) := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) K (w ^ (2 * n)), RatFunc.algebraMap_eq_C]
  have hval : y ^ (2 * n) - algebraMap k K (w ^ (2 * n)) =
      algebraMap (RatFunc k) K (curveRHS k n - RatFunc.C (w ^ (2 * n))) := by
    rw [hy, map_sub, hw_map]
  have hP1 : Pr.ord (curveRHS k n - RatFunc.C (w ^ (2 * n))) = 1 := by
    have h1 := hsum1
    rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hP, hram, Nat.cast_one, one_mul] at h1
    exact h1
  have hPr_ord : Pr.ord (curveRHS k n) = 0 := by
    have hnonneg : 0 ≤ Pr.ord (curveRHS k n) := by
      rw [curveRHS_eq_algebraMap, Place.ord_adicOfIrreducible_algebraMap]
      exact Nat.cast_nonneg _
    by_contra hne0
    have hcw0 : (RatFunc.C (w ^ (2 * n)) : RatFunc k) ≠ 0 := by
      rw [← RatFunc.algebraMap_eq_C, ne_eq, map_eq_zero]
      exact pow_ne_zero (2 * n) hw
    have hord_c : Pr.ord (RatFunc.C (w ^ (2 * n))) = 0 := by
      rw [← RatFunc.algebraMap_eq_C, Place.ord_algebraMap]
    have hsum : curveRHS k n + -(curveRHS k n - RatFunc.C (w ^ (2 * n))) =
        RatFunc.C (w ^ (2 * n)) := by ring
    have hne_sum : curveRHS k n + -(curveRHS k n - RatFunc.C (w ^ (2 * n))) ≠ 0 := by
      rwa [hsum]
    have hmin := Pr.min_ord_le_ord_add hne_sum
    rw [hsum, Place.ord_neg, hP1, hord_c] at hmin
    omega
  have := isSeparable_ratFunc hchar hgen hy
  have hFib_card : Fib.ncard = 2 * n :=
    ncard_fibre_ratFunc_eq_two_mul hn_even hn6 hgen hy r fun Q hQ ↦
      Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord
        (k := k) (k' := k) (F := RatFunc k) (F' := K) (P' := Q) hgen hy hchar
        (by rw [hQ, hPr_ord]; exact dvd_zero _)
  have hex_place : ∀ u ∈ Sc, ∃ Q ∈ Fib, 0 < Q.ord (y - algebraMap k K u) := by
    intro u hu
    simp only [Sc, Set.mem_ofPred_eq] at hu
    let ζ : k := u / w
    have hζ : ζ ^ (2 * n) = 1 := by
      rw [div_pow, hu, div_self (pow_ne_zero (2 * n) hw)]
    have hζ_inv : (ζ⁻¹) ^ (2 * n) = 1 := by
      rw [inv_pow, hζ, inv_one]
    have hy' : (algebraMap k K ζ⁻¹ * y) ^ (2 * n) =
        algebraMap (RatFunc k) K ((AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k) (curveRHS k n)) := by
      rw [mul_pow, ← map_pow, hζ_inv, map_one, one_mul, hy]
      rfl
    let σ := (exists_unique_algEquiv_of_ratFuncAut hn_even hn6 hgen hy AlgEquiv.refl hy').choose
    have hσ_spec :=
      (exists_unique_algEquiv_of_ratFuncAut hn_even hn6 hgen hy AlgEquiv.refl hy').choose_spec.1
    let Q : Place k K := σ.restrictScalars k • P
    have hQ_mem : Q ∈ Fib := by
      simp only [Fib, Set.mem_ofPred_eq]
      dsimp only [Pr]
      rw [← hP, Place.restrict_eq_iff_forall_ord_pos]
      intro f hf
      rw [Place.ord_smul]
      have hinv : (σ.restrictScalars k).symm (algebraMap (RatFunc k) K f) =
          algebraMap (RatFunc k) K f := by
        apply (σ.restrictScalars k).injective
        rw [AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply]
        exact (hσ_spec.1 f).symm
      rw [hinv, Place.ord_algebraMap_restrict k (RatFunc k)]
      have hramQ : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
        Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
      nlinarith
    have hσ_symm_y : (σ.restrictScalars k).symm y = algebraMap k K ζ * y := by
      apply (σ.restrictScalars k).injective
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply]
      rw [map_mul, σ.commutes, hσ_spec.2, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (div_ne_zero (fun h0 ↦ by
          rw [h0, zero_pow (by omega)] at hu
          exact pow_ne_zero (2 * n) hw hu.symm) hw), map_one, one_mul]
    have hQ_ord : 0 < Q.ord (y - algebraMap k K u) := by
      simp only [Q, Place.ord_smul, map_sub, hσ_symm_y, (σ.restrictScalars k).symm.commutes]
      have hζ_ne : ζ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hζ, h0, zero_pow (by omega)])
      have hfac : algebraMap k K ζ * y - algebraMap k K u =
          algebraMap k K ζ * (y - algebraMap k K w) := by
        have hζw : ζ * w = u := div_mul_cancel₀ u hw
        rw [mul_sub, ← map_mul, hζw]
      rw [hfac, P.ord_mul (by
        rw [ne_eq, map_eq_zero]
        exact hζ_ne) (by
          intro h0; rw [h0, Place.ord_zero] at hord1; omega),
        Place.ord_algebraMap, zero_add]
      exact hord1
    exact ⟨Q, hQ_mem, hQ_ord⟩
  have hex_root : ∀ Q ∈ Fib, ∃ u ∈ Sc, 0 < Q.ord (y - algebraMap k K u) := by
    intro Q hQ
    simp only [Fib, Set.mem_ofPred_eq] at hQ
    have hQ_ord_pow : 0 < Q.ord (y ^ (2 * n) - algebraMap k K (w ^ (2 * n))) := by
      rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hQ, hP1, mul_one]
      exact Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) Q)
    obtain ⟨ζ, hζ, hQ_ord⟩ :=
      exists_root_of_unity_ord_sub_pos (N := 2 * n) (by omega) hw Q hQ_ord_pow
    refine ⟨ζ * w, ?_, hQ_ord⟩
    simp only [Sc, Set.mem_ofPred_eq, mul_pow, hζ, one_mul]
  let φ : Fib → Sc := fun Q ↦
    if hPw : Q.1 = P then ⟨w, by simp [Sc]⟩
    else if hP'w : Q.1 = P' then ⟨w, by simp [Sc]⟩
    else ⟨(hex_root Q.1 Q.2).choose, (hex_root Q.1 Q.2).choose_spec.1⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨u, hu⟩
    obtain ⟨Q, hQ, hQord⟩ := hex_place u hu
    refine ⟨⟨Q, hQ⟩, ?_⟩
    simp only [φ]
    split_ifs with h1 h2'
    · subst h1
      ext1
      by_contra huw
      have hdiff : (y - algebraMap k K w) - (y - algebraMap k K u) =
          algebraMap k K (u - w) := by
        rw [map_sub]; ring
      have hne_diff : (y - algebraMap k K w) + -(y - algebraMap k K u) ≠ 0 := by
        rw [← sub_eq_add_neg, hdiff, ne_eq, map_eq_zero]
        exact sub_ne_zero.mpr (Ne.symm huw)
      have hmin := Q.min_ord_le_ord_add hne_diff
      rw [← sub_eq_add_neg, hdiff, Place.ord_algebraMap, Place.ord_neg] at hmin
      omega
    · subst h2'
      ext1
      by_contra huw
      have hdiff : (y - algebraMap k K w) - (y - algebraMap k K u) =
          algebraMap k K (u - w) := by
        rw [map_sub]; ring
      have hne_diff : (y - algebraMap k K w) + -(y - algebraMap k K u) ≠ 0 := by
        rw [← sub_eq_add_neg, hdiff, ne_eq, map_eq_zero]
        exact sub_ne_zero.mpr (Ne.symm huw)
      have hmin := Q.min_ord_le_ord_add hne_diff
      rw [← sub_eq_add_neg, hdiff, Place.ord_algebraMap, Place.ord_neg] at hmin
      omega
    · ext1
      have hQord' := (hex_root Q hQ).choose_spec.2
      by_contra hne_u
      have hdiff : (y - algebraMap k K (hex_root Q hQ).choose) - (y - algebraMap k K u) =
          algebraMap k K (u - (hex_root Q hQ).choose) := by
        rw [map_sub]; ring
      have hne_diff :
          (y - algebraMap k K (hex_root Q hQ).choose) + -(y - algebraMap k K u) ≠ 0 := by
        rw [← sub_eq_add_neg, hdiff, ne_eq, map_eq_zero]
        exact sub_ne_zero.mpr (Ne.symm hne_u)
      have hmin := Q.min_ord_le_ord_add hne_diff
      rw [← sub_eq_add_neg, hdiff, Place.ord_algebraMap, Place.ord_neg] at hmin
      omega
  have : Finite Fib := hFib_fin.to_subtype
  have : Finite Sc := hSc.1.to_subtype
  have := Fintype.ofFinite Fib
  have := Fintype.ofFinite Sc
  have hcard_eq : Fintype.card Fib = Fintype.card Sc := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hFib_card, hSc.2]
  have hφ_inj : Function.Injective φ :=
    (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq hcard_eq)).mpr hφ_surj
  have hP_fib : P ∈ Fib := hP
  have hP'_fib : P' ∈ Fib := hP'
  have hφ_eq : φ ⟨P, hP_fib⟩ = φ ⟨P', hP'_fib⟩ := by
    simp [φ]
  exact hne (congrArg Subtype.val (hφ_inj hφ_eq))

include hn_even hn6 hgen hy in
/-- Helper: if `P : Place k K` is fixed by `ρ` or `τ * ρ`, then `P` restricts to `X = 1` or
`X = -1` on `RatFunc k`. -/
private theorem restrict_eq_one_or_neg_one_of_smul_rho_eq {σ : K ≃ₐ[k] K}
    (hσx : σ (xElem k K) = (xElem k K)⁻¹) {P : Place k K}
    (hfix : σ.restrictScalars k • P = P) :
    P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (1 : k)) ∨
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k)) := by
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  have hσ_symm_x : (σ.restrictScalars k).symm (xElem k K) = (xElem k K)⁻¹ := by
    apply (σ.restrictScalars k).injective
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply, map_inv₀, hσx, inv_inv]
  have hord_x : P.ord (xElem k K) = 0 := by
    have hsmul : (σ.restrictScalars k • P).ord (xElem k K) =
        P.ord ((σ.restrictScalars k).symm (xElem k K)) := Place.ord_smul _ _ _
    rw [hfix, hσ_symm_x, Place.ord_inv] at hsmul
    omega
  have hQ0 : P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k)) := by
    intro h
    have h1 := ord_xElem_placeZero hn_even hn6 hgen hy
    rw [eq_placeZero_of_restrict hn_even hn6 hgen hy h] at hord_x
    omega
  have hQinf : P.restrict k (RatFunc k) ≠ Place.infty k := by
    intro h
    have h1 := ord_xElem_placeInfty hn_even hn6 hgen hy
    rw [eq_placeInfty_of_restrict hn_even hn6 hgen hy h] at hord_x
    omega
  obtain ⟨o, ho⟩ := (ratFuncPlaceEquiv (k := k)).surjective (P.restrict k (RatFunc k))
  rcases o with _ | r
  · rw [ratFuncPlaceEquiv_none] at ho
    exact absurd ho.symm hQinf
  · rw [ratFuncPlaceEquiv_some] at ho
    have hr0 : r ≠ 0 := by
      rintro rfl
      have hadic0 : Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)) =
          Place.adicOfIrreducible (irreducible_X (R := k)) := by
        congr 1
        simp
      exact hQ0 (ho.symm.trans hadic0)
    have hpos1 : 0 < P.ord (xElem k K - algebraMap k K r) := by
      have hr_map : algebraMap k K r = algebraMap (RatFunc k) K (RatFunc.C r) := by
        rw [IsScalarTower.algebraMap_apply k (RatFunc k) K r, RatFunc.algebraMap_eq_C]
      have hval : xElem k K - algebraMap k K r =
          algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C r) := by
        rw [xElem_def, map_sub, hr_map]
      rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), ← ho,
        Place.ord_adicOfIrreducible_X_sub_C_self]
      have hram_pos : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
        Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
      linarith
    have hpos2 : 0 < P.ord ((xElem k K)⁻¹ - algebraMap k K r) := by
      have hsmul : (σ.restrictScalars k • P).ord (xElem k K - algebraMap k K r) =
          P.ord ((σ.restrictScalars k).symm (xElem k K - algebraMap k K r)) :=
        Place.ord_smul _ _ _
      rw [hfix, map_sub, hσ_symm_x, (σ.restrictScalars k).symm.commutes] at hsmul
      linarith
    have hpos3 : 0 < P.ord ((xElem k K)⁻¹ - algebraMap k K r⁻¹) := by
      have hid : (xElem k K)⁻¹ - algebraMap k K r⁻¹ =
          -(algebraMap k K r⁻¹ * (xElem k K)⁻¹) * (xElem k K - algebraMap k K r) := by
        have hrC : algebraMap k K r ≠ 0 := by rw [ne_eq, map_eq_zero]; exact hr0
        rw [map_inv₀]
        field_simp [hx0, hrC]
        ring
      have hunit_ord : P.ord (-(algebraMap k K r⁻¹ * (xElem k K)⁻¹)) = 0 := by
        rw [Place.ord_neg, P.ord_mul (by rw [ne_eq, map_eq_zero]; exact inv_ne_zero hr0)
          (inv_ne_zero hx0), Place.ord_algebraMap, Place.ord_inv, hord_x]
        ring
      rw [hid, P.ord_mul (neg_ne_zero.mpr (mul_ne_zero
        (by rw [ne_eq, map_eq_zero]; exact inv_ne_zero hr0) (inv_ne_zero hx0)))
        (fun h0 ↦ by rw [h0, Place.ord_zero] at hpos1; omega), hunit_ord, zero_add]
      exact hpos1
    have hdiff : ((xElem k K)⁻¹ - algebraMap k K r⁻¹) - ((xElem k K)⁻¹ - algebraMap k K r) =
        algebraMap k K (r - r⁻¹) := by
      rw [map_sub]; ring
    have hrr : r - r⁻¹ = 0 := by
      by_contra hne
      have hne_sum : ((xElem k K)⁻¹ - algebraMap k K r⁻¹) +
          -((xElem k K)⁻¹ - algebraMap k K r) ≠ 0 := by
        rw [← sub_eq_add_neg, hdiff, ne_eq, map_eq_zero]
        exact hne
      have hmin := P.min_ord_le_ord_add hne_sum
      rw [← sub_eq_add_neg, hdiff, Place.ord_algebraMap, Place.ord_neg] at hmin
      omega
    have hr_sq : r ^ 2 = 1 := by
      have h1 : r = r⁻¹ := sub_eq_zero.mp hrr
      calc
        r ^ 2 = r * r := sq r
        _ = r * r⁻¹ := by nth_rw 2 [h1]
        _ = 1 := mul_inv_cancel₀ hr0
    rcases sq_eq_one_iff.mp hr_sq with rfl | rfl
    · left; exact ho.symm
    · right; exact ho.symm

include hn_even hn6 hgen hy in
/-- Helper: a place `P` above `x = 1` or `x = -1` has `P.ord x = 0` and `P.ord y = 0`. -/
private theorem ord_x_and_y_eq_zero_of_restrict_one_or_neg_one (h2 : (2 : k) ≠ 0) {r : k}
    (hr : r = 1 ∨ r = -1) {P : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C r)) :
    P.ord (xElem k K) = 0 ∧ P.ord y = 0 := by
  have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
  have hQ0 : P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k)) := by
    rw [hP]
    intro h
    have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C r)
      Polynomial.monic_X ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h))
    simp [hr0] at this
  have hQinf : P.restrict k (RatFunc k) ≠ Place.infty k := by
    rw [hP]
    exact Place.adicOfIrreducible_ne_infty _
  have h0 : P ≠ placeZero hn_even hn6 hgen hy := fun h ↦ hQ0 (h ▸ restrict_placeZero ..)
  have hinf : P ≠ placeInfty hn_even hn6 hgen hy := fun h ↦ hQinf (h ▸ restrict_placeInfty ..)
  refine ⟨ord_xElem_of_ne hn_even hn6 hgen hy h0 hinf, ?_⟩
  obtain ⟨α, hα⟩ := exists_pow_eq (by norm_num [h2] : ((2 : ℕ) : k) ≠ 0) (-1 : k)
  refine ord_yElem_of_ne hn_even hn6 hgen hy h2 hα h0 hinf (fun hα1 ↦ ?_) (fun hα2 ↦ ?_)
  · have := restrict_placeAlpha hn_even hn6 hgen hy h2 hα
    rw [← hα1, hP] at this
    have hrα : r = α := Place.adicOfIrreducible_X_sub_C_injective this
    subst hrα
    rcases hr with h1 | hm1
    · rw [h1, one_pow] at hα
      exact h2 (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp hα])
    · rw [hm1, neg_one_sq] at hα
      exact h2 (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp hα])
  · have := restrict_placeAlpha hn_even hn6 hgen hy h2
      (by linear_combination hα : (-α) ^ 2 = -1)
    rw [← hα2, hP] at this
    have hrα : r = -α := Place.adicOfIrreducible_X_sub_C_injective this
    have hα_neg : α = -r := by rw [hrα, neg_neg]
    subst hα_neg
    rcases hr with h1 | hm1
    · rw [h1, neg_one_sq] at hα
      exact h2 (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp hα])
    · rw [hm1, neg_neg, one_pow] at hα
      exact h2 (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp hα])

include hn_even hn6 hgen hy in
/-- **Lemma 2.3 (part 2)**: the fixed points of $\rho$ are precisely the $2n$ places above
$x = 1$. -/
theorem fixedPlaces_rho (hchar : ((2 * n : ℕ) : k) ≠ 0) (h2 : (2 : k) ≠ 0) :
    {P : Place k K | (rhoAut hn_even hn6 hgen hy).restrictScalars k • P = P} =
      {P : Place k K |
        P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (1 : k))} := by
  let ρ := rhoAut hn_even hn6 hgen hy
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  have hρ_symm_y : (ρ.restrictScalars k).symm y = y / xElem k K := by
    apply (ρ.restrictScalars k).injective
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply, map_div₀,
      rhoAut_apply_y, rhoAut_apply_x, div_inv_eq_mul, div_mul_cancel₀ _ hx0]
  ext P
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hfix
    rcases restrict_eq_one_or_neg_one_of_smul_rho_eq hn_even hn6 hgen hy
      (rhoAut_apply_x hn_even hn6 hgen hy) hfix with h1 | hm1
    · exact h1
    · exfalso
      have hdegP : P.degree = 1 :=
        Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P
          (isFunctionField_curve (k := k) (K := K))
      obtain ⟨hord_x, hord_y⟩ :=
        ord_x_and_y_eq_zero_of_restrict_one_or_neg_one hn_even hn6 hgen hy h2 (Or.inr rfl) hm1
      have hy_int : y ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
      have hval_lt := P.valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one
        (σ := ρ.restrictScalars k) hfix hdegP hy_int
      have hdiff_y : (ρ.restrictScalars k) y - y = y * (1 - xElem k K) / xElem k K := by
        rw [AlgEquiv.restrictScalars_apply, rhoAut_apply_y, sub_eq_iff_eq_add,
          div_eq_iff hx0, add_mul, div_mul_cancel₀ _ hx0]
        ring
      have hne_diff : y * (1 - xElem k K) / xElem k K ≠ 0 := by
        intro h0
        rw [← hdiff_y] at h0
        have h1 : xElem k K = 1 := by
          have hy0 : y ≠ 0 := y_ne_zero (by omega) hy
          have hnum0 : y * (1 - xElem k K) = 0 :=
            (div_eq_zero_iff.mp (hdiff_y ▸ h0)).resolve_right hx0
          have h1x : 1 - xElem k K = 0 := (mul_eq_zero.mp hnum0).resolve_left hy0
          exact (sub_eq_zero.mp h1x).symm
        have htr : Transcendental k (xElem k K) := by
          rw [xElem_def, transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective]
          exact RatFunc.transcendental_X
        exact htr ⟨X - 1, Polynomial.monic_X_sub_C 1 |>.ne_zero, by
          simp only [map_sub, aeval_X, aeval_one, h1, sub_self]⟩
      have hord_pos : 0 < P.ord (y * (1 - xElem k K) / xElem k K) := by
        rw [← hdiff_y]
        exact (P.valuation_lt_one_iff_ord_pos (hdiff_y ▸ hne_diff)).mp hval_lt
      have h1x_ne : 1 - xElem k K ≠ 0 := fun h0 ↦ hne_diff (by rw [h0, mul_zero, zero_div])
      rw [P.ord_div (mul_ne_zero (y_ne_zero (by omega) hy) h1x_ne) hx0,
        P.ord_mul (y_ne_zero (by omega) hy) h1x_ne, hord_y, hord_x] at hord_pos
      have hord_x_add1 : 0 < P.ord (xElem k K + 1) := by
        have hval : xElem k K + 1 =
            algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C (-1)) := by
          rw [xElem_def, ← RatFunc.algebraMap_eq_C, map_sub,
            ← IsScalarTower.algebraMap_apply k (RatFunc k) K, map_neg, map_one]; ring
        rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hm1,
          Place.ord_adicOfIrreducible_X_sub_C_self]
        have hram_pos : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
          Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
        linarith
      have hsum2 : (1 - xElem k K) + (xElem k K + 1) = algebraMap k K 2 := by
        rw [map_ofNat]
        ring
      have hne2 : (1 - xElem k K) + (xElem k K + 1) ≠ 0 := by
        rw [hsum2, ne_eq, map_eq_zero]
        exact h2
      have hmin := P.min_ord_le_ord_add hne2
      rw [hsum2, Place.ord_algebraMap] at hmin
      omega
  · intro hP1
    have hram : Place.ramificationIdx (RatFunc k) P = 1 :=
      ramificationIdx_eq_one_of_restrict_one_or_neg_one
        hgen hy hchar h2 (Or.inl rfl) hP1
    have hρP1 : (ρ.restrictScalars k • P).restrict k (RatFunc k) =
        Place.adicOfIrreducible (irreducible_X_sub_C (1 : k)) := by
      have hrec : (ratFuncRecip k) • Place.adicOfIrreducible (irreducible_X_sub_C (1 : k)) =
          Place.adicOfIrreducible (irreducible_X_sub_C (1 : k)) := by
        simpa using smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_div (ratFuncRecip k)
          (one_ne_zero : (1 : k) ≠ 0) (by simp) (one_ne_zero : (1 : k) ≠ 0)
      rw [← hrec, Place.restrict_eq_iff_forall_ord_pos]
      intro f hf
      rw [Place.ord_smul]
      have hinv : (ρ.restrictScalars k).symm (algebraMap (RatFunc k) K f) =
          algebraMap (RatFunc k) K ((ratFuncRecip k).symm f) := by
        apply (ρ.restrictScalars k).injective
        rw [AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply,
          rhoAut_apply_ratFunc, AlgEquiv.apply_symm_apply]
      rw [hinv, Place.ord_algebraMap_restrict k (RatFunc k), hP1, hram, Nat.cast_one, one_mul]
      rwa [Place.ord_smul] at hf
    obtain ⟨c, hc⟩ := exists_pow_eq hchar (2 : k)
    have hc0 : c ≠ 0 := fun h ↦ by
      rw [h, zero_pow (by omega)] at hc
      exact h2 hc.symm
    have hord_pow := ord_y_pow_sub_two_eq_one_of_restrict_one hn6 hgen hy hchar h2 hP1
    rw [← hc] at hord_pow
    obtain ⟨ζ, hζ, hord1⟩ := exists_root_of_unity_ord_sub_pos
      (N := 2 * n) (by omega) hc0 P (by rw [hord_pow]; exact zero_lt_one)
    have hζ0 : ζ ≠ 0 := fun h ↦ one_ne_zero (by rw [← hζ, h, zero_pow (by omega)])
    obtain ⟨hord_x, hord_y⟩ :=
      ord_x_and_y_eq_zero_of_restrict_one_or_neg_one hn_even hn6 hgen hy h2 (Or.inl rfl) hP1
    have hord_x_sub1 : 0 < P.ord (xElem k K - 1) := by
      have hval : xElem k K - 1 =
          algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C 1) := by
        rw [xElem_def, ← RatFunc.algebraMap_eq_C, map_sub,
          ← IsScalarTower.algebraMap_apply k (RatFunc k) K, map_one]
      rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hP1,
        Place.ord_adicOfIrreducible_X_sub_C_self]
      have hram_pos : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
        Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
      linarith
    have hord_diff_y : 0 < P.ord (y / xElem k K - y) := by
      have hid : y / xElem k K - y = -y * (xElem k K - 1) / xElem k K := by
        rw [sub_eq_iff_eq_add, div_eq_iff hx0, add_mul, div_mul_cancel₀ _ hx0]
        ring
      rw [hid, P.ord_div (mul_ne_zero (neg_ne_zero.mpr (y_ne_zero (by omega) hy)) (fun h0 ↦ by
        rw [h0, Place.ord_zero] at hord_x_sub1; omega)) hx0,
        P.ord_mul (neg_ne_zero.mpr (y_ne_zero (by omega) hy)) (fun h0 ↦ by
          rw [h0, Place.ord_zero] at hord_x_sub1; omega), Place.ord_neg, hord_y, hord_x]
      omega
    have hord2 : 0 < (ρ.restrictScalars k • P).ord (y - algebraMap k K (ζ * c)) := by
      rw [Place.ord_smul, map_sub, hρ_symm_y, (ρ.restrictScalars k).symm.commutes]
      have hdecomp : y / xElem k K - algebraMap k K (ζ * c) =
          (y / xElem k K - y) + (y - algebraMap k K (ζ * c)) := by ring
      have hne_sum : (y / xElem k K - y) + (y - algebraMap k K (ζ * c)) ≠ 0 := by
        intro h0
        have heq : y / xElem k K = algebraMap k K (ζ * c) := by linear_combination h0
        have hpow : (y / xElem k K) ^ (2 * n) = algebraMap k K 2 := by
          rw [heq, ← map_pow, mul_pow, hζ, one_mul, hc]
        have hpow' : (y / xElem k K) ^ (2 * n) =
            algebraMap (RatFunc k) K (ratFuncRecip k (curveRHS k n)) := by
          rw [div_pow, hy, xElem_def, ← map_pow, ← map_div₀,
            ratFuncRecip_apply_curveRHS k (by omega)]
        rw [hpow'] at hpow
        have htr : Transcendental k (ratFuncRecip k (curveRHS k n)) := by
          intro halg
          have halg2 : IsAlgebraic k (curveRHS k n) := by
            have := halg.algHom (ratFuncRecip k).symm.toAlgHom
            simpa using this
          have hord0 := ord_curveRHS_adicZero k n
          rw [Place.ord_eq_zero_of_isAlgebraic _ halg2] at hord0
          omega
        have htrK : Transcendental k
            (algebraMap (RatFunc k) K (ratFuncRecip k (curveRHS k n))) :=
          (transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective).mpr htr
        exact htrK ⟨X - C 2, Polynomial.monic_X_sub_C 2 |>.ne_zero, by
          simp only [map_sub, aeval_X, hpow, map_ofNat, sub_self]⟩
      rw [hdecomp]
      exact lt_of_lt_of_le (lt_min hord_diff_y hord1) (P.min_ord_le_ord_add hne_sum)
    have hpow_w : (ζ * c) ^ (2 * n) = 2 := by
      rw [mul_pow, hζ, one_mul, hc]
    have hord_pow_w : P.ord (y ^ (2 * n) - algebraMap k K ((ζ * c) ^ (2 * n))) = 1 := by
      rw [hpow_w]
      exact ord_y_pow_sub_two_eq_one_of_restrict_one hn6 hgen hy hchar h2 hP1
    have heq := eq_of_restrict_eq_of_ord_y_sub_pos hn_even hn6 hgen hy hchar
      (mul_ne_zero hζ0 hc0) hP1 hρP1 hram hord1 hord2 hord_pow_w
    exact heq.symm

include hn_even hn6 hgen hy in
/-- **Lemma 2.3 (part 3)**: the fixed points of $\tau\rho$ are precisely the $2n$ places above
$x = -1$. -/
theorem fixedPlaces_tau_mul_rho (hchar : ((2 * n : ℕ) : k) ≠ 0) (h2 : (2 : k) ≠ 0) :
    {P : Place k K |
        (tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy).restrictScalars k • P = P} =
      {P : Place k K |
        P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k))} := by
  let τ := tauAut hn_even hn6 hgen hy
  let ρ := rhoAut hn_even hn6 hgen hy
  let τρ := τ * ρ
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  have hτρ_x : τρ (xElem k K) = (xElem k K)⁻¹ := by
    change τ (ρ (xElem k K)) = (xElem k K)⁻¹
    rw [rhoAut_apply_x, map_inv₀, tauAut_apply_x]
  have hτρ_y : τρ y = -(y / xElem k K) := by
    change τ (ρ y) = -(y / xElem k K)
    rw [rhoAut_apply_y, map_div₀, tauAut_apply_y, tauAut_apply_x, neg_div]
  have hτρ_symm_y : (τρ.restrictScalars k).symm y = -(y / xElem k K) := by
    apply (τρ.restrictScalars k).injective
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply, map_neg, map_div₀,
      hτρ_y, hτρ_x, neg_div, neg_neg, div_inv_eq_mul, div_mul_cancel₀ _ hx0]
  ext P
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hfix
    rcases restrict_eq_one_or_neg_one_of_smul_rho_eq hn_even hn6 hgen hy hτρ_x hfix with h1 | hm1
    · exfalso
      have hdegP : P.degree = 1 :=
        Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P
          (isFunctionField_curve (k := k) (K := K))
      obtain ⟨hord_x, hord_y⟩ :=
        ord_x_and_y_eq_zero_of_restrict_one_or_neg_one hn_even hn6 hgen hy h2 (Or.inl rfl) h1
      have hy_int : y ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
      have hval_lt := P.valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one
        (σ := τρ.restrictScalars k) hfix hdegP hy_int
      have hdiff_y : (τρ.restrictScalars k) y - y = -y * (xElem k K + 1) / xElem k K := by
        rw [AlgEquiv.restrictScalars_apply, hτρ_y]
        field_simp [hx0]
        ring
      have hne_diff : -y * (xElem k K + 1) / xElem k K ≠ 0 := by
        intro h0
        rw [← hdiff_y] at h0
        have h1' : xElem k K = -1 := by
          have hy0 : -y ≠ 0 := neg_ne_zero.mpr (y_ne_zero (by omega) hy)
          have hnum0 : -y * (xElem k K + 1) = 0 :=
            (div_eq_zero_iff.mp (hdiff_y ▸ h0)).resolve_right hx0
          have h1x : xElem k K + 1 = 0 := (mul_eq_zero.mp hnum0).resolve_left hy0
          exact eq_neg_of_add_eq_zero_left h1x
        have htr : Transcendental k (xElem k K) := by
          rw [xElem_def, transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective]
          exact RatFunc.transcendental_X
        exact htr ⟨X - C (-1), Polynomial.monic_X_sub_C (-1) |>.ne_zero, by
          simp only [map_sub, aeval_X, h1', map_neg, map_one, sub_self]⟩
      have hord_pos : 0 < P.ord (-y * (xElem k K + 1) / xElem k K) := by
        rw [← hdiff_y]
        exact (P.valuation_lt_one_iff_ord_pos (hdiff_y ▸ hne_diff)).mp hval_lt
      have hx1_ne : xElem k K + 1 ≠ 0 := fun h0 ↦ hne_diff (by rw [h0, mul_zero, zero_div])
      rw [P.ord_div (mul_ne_zero (neg_ne_zero.mpr (y_ne_zero (by omega) hy)) hx1_ne) hx0,
        P.ord_mul (neg_ne_zero.mpr (y_ne_zero (by omega) hy)) hx1_ne,
        Place.ord_neg, hord_y, hord_x] at hord_pos
      have hord_x_sub1 : 0 < P.ord (xElem k K - 1) := by
        have hval : xElem k K - 1 =
            algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C 1) := by
          rw [xElem_def, ← RatFunc.algebraMap_eq_C, map_sub,
            ← IsScalarTower.algebraMap_apply k (RatFunc k) K, map_one]
        rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), h1,
          Place.ord_adicOfIrreducible_X_sub_C_self]
        have hram_pos : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
          Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
        linarith
      have hsum2 : (xElem k K + 1) + -(xElem k K - 1) = algebraMap k K 2 := by
        rw [map_ofNat]
        ring
      have hne2 : (xElem k K + 1) + -(xElem k K - 1) ≠ 0 := by
        rw [hsum2, ne_eq, map_eq_zero]
        exact h2
      have hmin := P.min_ord_le_ord_add hne2
      rw [hsum2, Place.ord_algebraMap, Place.ord_neg] at hmin
      omega
    · exact hm1
  · intro hPm1
    have hram : Place.ramificationIdx (RatFunc k) P = 1 :=
      ramificationIdx_eq_one_of_restrict_one_or_neg_one
        hgen hy hchar h2 (Or.inr rfl) hPm1
    have hτρPm1 : (τρ.restrictScalars k • P).restrict k (RatFunc k) =
        Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k)) := by
      have hrec : (ratFuncRecip k) • Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k)) =
          Place.adicOfIrreducible (irreducible_X_sub_C (-1 : k)) := by
        have h := smul_adicOfIrreducible_X_sub_C_of_apply_X_eq_div (ratFuncRecip k)
          (one_ne_zero : (1 : k) ≠ 0) (by simp) (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0))
        have hdiv : (1 : k) / (-1 : k) = -1 := by norm_num
        rwa [hdiv] at h
      rw [← hrec, Place.restrict_eq_iff_forall_ord_pos]
      intro f hf
      rw [Place.ord_smul]
      have hinv : (τρ.restrictScalars k).symm (algebraMap (RatFunc k) K f) =
          algebraMap (RatFunc k) K ((ratFuncRecip k).symm f) := by
        apply (τρ.restrictScalars k).injective
        rw [AlgEquiv.apply_symm_apply, AlgEquiv.restrictScalars_apply]
        symm
        change τ (ρ (algebraMap (RatFunc k) K ((ratFuncRecip k).symm f))) = _
        rw [rhoAut_apply_ratFunc, tauAut_apply_ratFunc, AlgEquiv.apply_symm_apply]
      rw [hinv, Place.ord_algebraMap_restrict k (RatFunc k), hPm1, hram, Nat.cast_one, one_mul]
      rwa [Place.ord_smul] at hf
    obtain ⟨c, hc⟩ := exists_pow_eq hchar (-2 : k)
    have hc0 : c ≠ 0 := fun h ↦ by
      rw [h, zero_pow (by omega)] at hc
      exact neg_ne_zero.mpr h2 hc.symm
    have hord_pow := ord_y_pow_add_two_eq_one_of_restrict_neg_one hn_even hn6 hgen hy hchar h2 hPm1
    rw [← hc] at hord_pow
    obtain ⟨ζ, hζ, hord1⟩ := exists_root_of_unity_ord_sub_pos
      (N := 2 * n) (by omega) hc0 P (by rw [hord_pow]; exact zero_lt_one)
    have hζ0 : ζ ≠ 0 := fun h ↦ one_ne_zero (by rw [← hζ, h, zero_pow (by omega)])
    obtain ⟨hord_x, hord_y⟩ :=
      ord_x_and_y_eq_zero_of_restrict_one_or_neg_one hn_even hn6 hgen hy h2 (Or.inr rfl) hPm1
    have hord_x_add1 : 0 < P.ord (xElem k K + 1) := by
      have hval : xElem k K + 1 =
          algebraMap (RatFunc k) K (RatFunc.X - RatFunc.C (-1)) := by
        rw [xElem_def, ← RatFunc.algebraMap_eq_C, map_sub,
          ← IsScalarTower.algebraMap_apply k (RatFunc k) K, map_neg, map_one]; ring
      rw [hval, Place.ord_algebraMap_restrict k (RatFunc k), hPm1,
        Place.ord_adicOfIrreducible_X_sub_C_self]
      have hram_pos : (0 : ℤ) < Place.ramificationIdx (RatFunc k) P :=
        Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc k) P)
      linarith
    have hord_diff_y : 0 < P.ord (-(y / xElem k K) - y) := by
      have hid : -(y / xElem k K) - y = -y * (xElem k K + 1) / xElem k K := by
        field_simp [hx0]
        ring
      rw [hid, P.ord_div (mul_ne_zero (neg_ne_zero.mpr (y_ne_zero (by omega) hy)) (fun h0 ↦ by
        rw [h0, Place.ord_zero] at hord_x_add1; omega)) hx0,
        P.ord_mul (neg_ne_zero.mpr (y_ne_zero (by omega) hy)) (fun h0 ↦ by
          rw [h0, Place.ord_zero] at hord_x_add1; omega), Place.ord_neg, hord_y, hord_x]
      omega
    have hord2 : 0 < (τρ.restrictScalars k • P).ord (y - algebraMap k K (ζ * c)) := by
      rw [Place.ord_smul, map_sub, hτρ_symm_y, (τρ.restrictScalars k).symm.commutes]
      have hdecomp : -(y / xElem k K) - algebraMap k K (ζ * c) =
          (-(y / xElem k K) - y) + (y - algebraMap k K (ζ * c)) := by ring
      have hne_sum : (-(y / xElem k K) - y) + (y - algebraMap k K (ζ * c)) ≠ 0 := by
        intro h0
        have heq : -(y / xElem k K) = algebraMap k K (ζ * c) := by linear_combination h0
        have hpow : (-(y / xElem k K)) ^ (2 * n) = algebraMap k K (-2) := by
          rw [heq, ← map_pow, mul_pow, hζ, one_mul, hc]
        have hpow' : (-(y / xElem k K)) ^ (2 * n) =
            algebraMap (RatFunc k) K (ratFuncRecip k (curveRHS k n)) := by
          rw [Even.neg_pow (even_two_mul n), div_pow, hy, xElem_def, ← map_pow, ← map_div₀,
            ratFuncRecip_apply_curveRHS k (by omega)]
        rw [hpow'] at hpow
        have htr : Transcendental k (ratFuncRecip k (curveRHS k n)) := by
          intro halg
          have halg2 : IsAlgebraic k (curveRHS k n) := by
            have := halg.algHom (ratFuncRecip k).symm.toAlgHom
            simpa using this
          have hord0 := ord_curveRHS_adicZero k n
          rw [Place.ord_eq_zero_of_isAlgebraic _ halg2] at hord0
          omega
        have htrK : Transcendental k
            (algebraMap (RatFunc k) K (ratFuncRecip k (curveRHS k n))) :=
          (transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective).mpr htr
        exact htrK ⟨X - C (-2), Polynomial.monic_X_sub_C (-2) |>.ne_zero, by
          simp only [map_sub, aeval_X, hpow, map_neg, map_ofNat, sub_self]⟩
      rw [hdecomp]
      exact lt_of_lt_of_le (lt_min hord_diff_y hord1) (P.min_ord_le_ord_add hne_sum)
    have hpow_w : (ζ * c) ^ (2 * n) = -2 := by
      rw [mul_pow, hζ, one_mul, hc]
    have hord_pow_w : P.ord (y ^ (2 * n) - algebraMap k K ((ζ * c) ^ (2 * n))) = 1 := by
      rw [hpow_w]
      exact ord_y_pow_add_two_eq_one_of_restrict_neg_one hn_even hn6 hgen hy hchar h2 hPm1
    have heq := eq_of_restrict_eq_of_ord_y_sub_pos hn_even hn6 hgen hy hchar
      (mul_ne_zero hζ0 hc0) hPm1 hτρPm1 hram hord1 hord2 hord_pow_w
    exact heq.symm

include hn_even hn6 hgen hy in
theorem ncard_fixedPlaces_rho (hchar : ((2 * n : ℕ) : k) ≠ 0) (h2 : (2 : k) ≠ 0) :
    {P : Place k K | (rhoAut hn_even hn6 hgen hy).restrictScalars k • P = P}.ncard = 2 * n := by
  rw [fixedPlaces_rho hn_even hn6 hgen hy hchar h2]
  exact ncard_fibre_ratFunc_eq_two_mul hn_even hn6 hgen hy 1 fun P hP1 ↦
    ramificationIdx_eq_one_of_restrict_one_or_neg_one hgen hy hchar h2 (Or.inl rfl) hP1

include hn_even hn6 hgen hy in
theorem ncard_fixedPlaces_tau_mul_rho (hchar : ((2 * n : ℕ) : k) ≠ 0) (h2 : (2 : k) ≠ 0) :
    {P : Place k K |
        (tauAut hn_even hn6 hgen hy * rhoAut hn_even hn6 hgen hy).restrictScalars k • P = P}.ncard =
      2 * n := by
  rw [fixedPlaces_tau_mul_rho hn_even hn6 hgen hy hchar h2]
  exact ncard_fibre_ratFunc_eq_two_mul hn_even hn6 hgen hy (-1) fun P hPm1 ↦
    ramificationIdx_eq_one_of_restrict_one_or_neg_one hgen hy hchar h2 (Or.inr rfl) hPm1

end FixedPoints

end Papers.arxiv_2609_03050
