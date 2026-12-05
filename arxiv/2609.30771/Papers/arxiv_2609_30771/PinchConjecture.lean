module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Pinch's conjecture on
   $a$-convexity", arXiv:2609.30771, https://arxiv.org/abs/2609.30771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.TransfiniteDiameter.HewittZuckerman
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2609_30771.Preliminaries

import PaperLib.Analysis.Approximation.TransfiniteDiameter.FergusonKernel
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2609_30771.BernsteinPositivity

/-!
# Proof of Pinch's Conjecture on $a$-Convexity

This module completes the proof of Pinch's conjecture from John M. Campbell's paper *Pinch's
conjecture on $a$-convexity* (`arXiv:2609.30771`), together with intended-domain non-vacuity
witnesses on rational integers and on the non-integer quadratic algebraic integer
$(3 + \sqrt{5}) / 2$.

## Main declarations

* `Papers.arxiv_2609_30771.transfiniteDiameter_Icc_zero_one_union_singleton`,
  `Papers.arxiv_2609_30771.transfiniteDiameter_Icc_insert_lt_one`: exact transfinite diameter
  $1/4 < 1$ of $[0, 1] \cup \{a\}$ for any $a \in \mathbb{R}$.
* `Papers.arxiv_2609_30771.exists_intPoly_eval_Ioo_on_compact_diff`: construction of an integer
  polynomial $Q \in \mathbb{Z}[X]$ vanishing at $0$ and $1$ and taking values in $(0, 1)$ on
  $K \setminus \{0, 1\}$ when $K$ is compact with $0, 1 \in K$, $d(K) < 1$, and
  $J_0(K, \mathbb{Z}) = \{0, 1\}$.
* `Papers.arxiv_2609_30771.pinch_conjecture`,
  `Papers.arxiv_2609_30771.pinch_conjecture_re`: Pinch's conjecture: every nontrivial algebraic
  conjugate $z$ of a sparse, totally real algebraic integer $a \in \mathbb{R}$ satisfies
  $z \in (0, 1)$.
* `Papers.arxiv_2609_30771.isAConvex_range_intCast`,
  `Papers.arxiv_2609_30771.isSparse_intCast`, `Papers.arxiv_2609_30771.intCast_witness`,
  `Papers.arxiv_2609_30771.two_witness`: integer witnesses for $a$-convexity, sparsity,
  total reality, and integrality.
* `Papers.arxiv_2609_30771.goldenSq_isIntegral`,
  `Papers.arxiv_2609_30771.goldenSq_isTotallyReal`,
  `Papers.arxiv_2609_30771.goldenSq_isSparse`,
  `Papers.arxiv_2609_30771.goldenSq_isNontrivialConjugate`,
  `Papers.arxiv_2609_30771.goldenSq_pinch_witness`: non-degenerate quadratic witness
  $a_0 = (3 + \sqrt{5}) / 2$ with nontrivial conjugate $z_0 = (3 - \sqrt{5}) / 2 \in (0, 1)$.

## Source correspondence

* `aconvexityV94.tex` (`arXiv:2609.30771`):
  - Section 2 (`\label{dKless1}`, `\eqref{dKlimsup}`):
    `transfiniteDiameter_Icc_zero_one_union_singleton`, `transfiniteDiameter_Icc_insert_lt_one`.
  - Section 2: `exists_intPoly_eval_Ioo_on_compact_diff`.
  - Section 2.1 (`Proof of Pinch's conjecture`): `pinch_conjecture`, `pinch_conjecture_re`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30771

open Polynomial Topology

section TransfiniteDiameterAndSeparation

/-- The transfinite diameter of `[0, 1] ∪ {a}` equals `1 / 4` for every `a : ℝ`. -/
theorem transfiniteDiameter_Icc_zero_one_union_singleton (a : ℝ) :
    Real.transfiniteDiameter (Set.Icc (0 : ℝ) 1 ∪ {a}) = 1 / 4 := by
  rw [Set.union_singleton, Real.transfiniteDiameter_insert_eq isCompact_Icc a,
    Real.transfiniteDiameter_Icc zero_le_one]
  norm_num

/-- The transfinite diameter of `[0, 1] ∪ {a}` is strictly less than `1` for every `a : ℝ`. -/
theorem transfiniteDiameter_Icc_insert_lt_one (a : ℝ) :
    Real.transfiniteDiameter (Set.Icc (0 : ℝ) 1 ∪ {a}) < 1 := by
  rw [transfiniteDiameter_Icc_zero_one_union_singleton]
  norm_num

private lemma aeval_ofReal {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
    [IsScalarTower R ℝ ℂ] (x : ℝ) (p : R[X]) :
    Polynomial.aeval (x : ℂ) p = ((Polynomial.aeval x p : ℝ) : ℂ) := by
  have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R ℝ ℂ) x p
  simpa using h

private lemma aeval_int_eq_intCast_eval (p : ℤ[X]) (n : ℤ) :
    Polynomial.aeval (n : ℝ) p = ((p.eval n : ℤ) : ℝ) := by
  rw [Polynomial.aeval_def]
  exact (Polynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℝ) n).symm

private lemma eval_int_eq_zero_of_mem_smallIntPolys {K : Set ℝ} (hK : IsCompact K)
    {g : ℤ[X]} (hg : g ∈ Polynomial.smallIntPolys K) {n : ℤ} (hn : (n : ℝ) ∈ K) :
    g.eval n = 0 := by
  have hlt := (Polynomial.mem_smallIntPolys_iff_forall_abs_eval_lt hK).mp hg (n : ℝ) hn
  rw [aeval_int_eq_intCast_eval] at hlt
  have hlt_int : |g.eval n| < (1 : ℤ) := by exact_mod_cast hlt
  exact Int.abs_lt_one_iff.mp hlt_int

/-- For any compact `K ⊆ ℝ` containing `{0, 1}` with `Real.transfiniteDiameter K < 1` and
`Polynomial.conjugateClosedIntegers K = {0, 1}`, there exists `Q : ℤ[X]` vanishing at `0` and `1`
such that `0 < Polynomial.aeval x Q < 1` on `K \ {0, 1}`. -/
theorem exists_intPoly_eval_Ioo_on_compact_diff {K : Set ℝ} (hK : IsCompact K)
    (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K) (hd : Real.transfiniteDiameter K < 1)
    (hJ0 : Polynomial.conjugateClosedIntegers K = ({0, 1} : Set ℝ)) :
    ∃ Q : ℤ[X], Q.eval 0 = 0 ∧ Q.eval 1 = 0 ∧
      ∀ x ∈ K \ ({0, 1} : Set ℝ), 0 < Polynomial.aeval x Q ∧ Polynomial.aeval x Q < 1 := by
  classical
  by_cases hne : (K \ ({0, 1} : Set ℝ)).Nonempty
  · obtain ⟨ξ, hξK, hξ01⟩ := hne
    have halg : Polynomial.algebraicKernel K = ({0, 1} : Set ℝ) :=
      (Polynomial.ferguson_algebraicKernel_eq_conjugateClosedIntegers hK hd).trans hJ0
    have hp_ex : ∃ p ∈ Polynomial.smallIntPolys K, Polynomial.aeval ξ p ≠ 0 := by
      by_contra h
      push Not at h
      have hξ_alg : ξ ∈ Polynomial.algebraicKernel K := ⟨hξK, h⟩
      rw [halg] at hξ_alg
      exact hξ01 hξ_alg
    obtain ⟨p, hp_small, hp_xi⟩ := hp_ex
    have hp_map_ne : p.map (Int.castRingHom ℝ) ≠ 0 := by
      intro hzero
      apply hp_xi
      have hev : Polynomial.aeval ξ p = (p.map (Int.castRingHom ℝ)).eval ξ := by
        simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [hev, hzero, Polynomial.eval_zero]
    let Z : Finset ℝ :=
      (p.map (Int.castRingHom ℝ)).roots.toFinset.filter (fun x ↦ x ∈ K ∧ x ∉ ({0, 1} : Set ℝ))
    have hq_ex : ∀ x : ℝ,
        ∃ g : ℤ[X], x ∈ Z → g ∈ Polynomial.smallIntPolys K ∧ Polynomial.aeval x g ≠ 0 := by
      intro x
      by_cases hxZ : x ∈ Z
      · have hxK : x ∈ K ∧ x ∉ ({0, 1} : Set ℝ) := (Finset.mem_filter.mp hxZ).2
        have hx_not : x ∉ Polynomial.algebraicKernel K := by
          rw [halg]
          exact hxK.2
        have hg_ex : ∃ g ∈ Polynomial.smallIntPolys K, Polynomial.aeval x g ≠ 0 := by
          by_contra h
          push Not at h
          exact hx_not ⟨hxK.1, h⟩
        obtain ⟨g, hg1, hg2⟩ := hg_ex
        exact ⟨g, fun _ ↦ ⟨hg1, hg2⟩⟩
      · exact ⟨0, fun hx' ↦ False.elim (hxZ hx')⟩
    choose q hq using hq_ex
    let S : Finset ℤ[X] := insert p (Z.image q)
    have hS_ne : S.Nonempty := ⟨p, Finset.mem_insert_self p _⟩
    have hS_small : ∀ g ∈ S, g ∈ Polynomial.smallIntPolys K := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg'
      · exact hp_small
      · obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp hg'
        exact (hq x hxZ).1
    have hS_eval0 : ∀ g ∈ S, g.eval 0 = 0 := fun g hg ↦
      eval_int_eq_zero_of_mem_smallIntPolys hK (hS_small g hg) (by simpa using h0)
    have hS_eval1 : ∀ g ∈ S, g.eval 1 = 0 := fun g hg ↦
      eval_int_eq_zero_of_mem_smallIntPolys hK (hS_small g hg) (by simpa using h1)
    let normOf : ℤ[X] → ℝ := fun g ↦
      Polynomial.weightedSupNorm (fun _ ↦ 1) K (g.map (Int.castRingHom ℝ))
    let ρ : ℝ := S.sup' hS_ne normOf
    have hρ_nn : 0 ≤ ρ :=
      le_trans (Polynomial.weightedSupNorm_nonneg _ _ _)
        (Finset.le_sup' normOf (Finset.mem_insert_self p _))
    have hρ_lt : ρ < 1 := by
      obtain ⟨g₀, hg₀S, hg₀⟩ := Finset.exists_mem_eq_sup' hS_ne normOf
      change S.sup' hS_ne normOf < 1
      rw [hg₀]
      exact Polynomial.mem_smallIntPolys_iff.mp (hS_small g₀ hg₀S)
    have htend : Filter.Tendsto (fun k : ℕ ↦ (S.card : ℝ) * ρ ^ k) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul (S.card : ℝ))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
    let N : ℕ := max M 1
    have h2N_ne : 2 * N ≠ 0 := by omega
    have hN_lt : (S.card : ℝ) * ρ ^ (2 * N) < 1 := hM (2 * N) (by omega)
    let Q : ℤ[X] := ∑ g ∈ S, g ^ (2 * N)
    refine ⟨Q, ?_, ?_, ?_⟩
    · simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_pow]
      exact Finset.sum_eq_zero fun g hg ↦ by rw [hS_eval0 g hg, zero_pow h2N_ne]
    · simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_pow]
      exact Finset.sum_eq_zero fun g hg ↦ by rw [hS_eval1 g hg, zero_pow h2N_ne]
    · intro x hx
      rcases hx with ⟨hxK, hx01⟩
      have hQ_eval : Polynomial.aeval x Q = ∑ g ∈ S, (Polynomial.aeval x g) ^ (2 * N) := by
        simp [Q]
      have hterm_nn : ∀ g ∈ S, 0 ≤ (Polynomial.aeval x g) ^ (2 * N) := by
        intro g _
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) N
      have hterm_pos : ∃ g ∈ S, 0 < (Polynomial.aeval x g) ^ (2 * N) := by
        by_cases hpx : Polynomial.aeval x p = 0
        · have hx_root : x ∈ (p.map (Int.castRingHom ℝ)).roots.toFinset := by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_map_ne, Polynomial.IsRoot.def,
              Polynomial.eval_map]
            simpa [Polynomial.aeval_def] using hpx
          have hxZ : x ∈ Z := Finset.mem_filter.mpr ⟨hx_root, hxK, hx01⟩
          refine ⟨q x, Finset.mem_insert_of_mem (Finset.mem_image_of_mem q hxZ), ?_⟩
          rw [pow_mul]
          exact pow_pos (sq_pos_of_ne_zero (hq x hxZ).2) N
        · refine ⟨p, Finset.mem_insert_self p _, ?_⟩
          rw [pow_mul]
          exact pow_pos (sq_pos_of_ne_zero hpx) N
      refine ⟨?_, ?_⟩
      · rw [hQ_eval]
        exact Finset.sum_pos' hterm_nn hterm_pos
      · have hterm_le : ∀ g ∈ S, (Polynomial.aeval x g) ^ (2 * N) ≤ ρ ^ (2 * N) := by
          intro g hg
          have hle_norm : |Polynomial.aeval x g| ≤ normOf g := by
            have h1 := Polynomial.le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK
              continuousOn_const (g.map (Int.castRingHom ℝ)) hxK
            simpa [normOf, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h1
          have hle_ρ : |Polynomial.aeval x g| ≤ ρ :=
            hle_norm.trans (Finset.le_sup' normOf hg)
          calc
            (Polynomial.aeval x g) ^ (2 * N) = ((Polynomial.aeval x g) ^ 2) ^ N := by
              rw [pow_mul]
            _ = (|Polynomial.aeval x g| ^ 2) ^ N := by rw [sq_abs]
            _ = |Polynomial.aeval x g| ^ (2 * N) := by rw [← pow_mul]
            _ ≤ ρ ^ (2 * N) := pow_le_pow_left₀ (abs_nonneg _) hle_ρ (2 * N)
        calc
          Polynomial.aeval x Q = ∑ g ∈ S, (Polynomial.aeval x g) ^ (2 * N) := hQ_eval
          _ ≤ ∑ _ ∈ S, ρ ^ (2 * N) := Finset.sum_le_sum hterm_le
          _ = (S.card : ℝ) * ρ ^ (2 * N) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < 1 := hN_lt
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, by simp, by simp, fun x hx ↦ ?_⟩
    rw [hne] at hx
    exact False.elim hx

end TransfiniteDiameterAndSeparation

section PinchConjecture

private lemma eq_of_monic_dvd_irreducible_monic {F : Type*} [Field F] {p q : F[X]}
    (hp_mon : p.Monic) (hp_deg : 0 < p.natDegree) (hq_mon : q.Monic) (hq_irr : Irreducible q)
    (hdvd : p ∣ q) : p = q := by
  obtain ⟨r, hr⟩ := hdvd
  rcases hq_irr.isUnit_or_isUnit hr with hp_u | hr_u
  · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hp_u) hp_deg.ne'
  · obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hr_u
    have hlc : q.leadingCoeff = p.leadingCoeff * r.leadingCoeff := by
      rw [hr, Polynomial.leadingCoeff_mul]
    rw [hq_mon.leadingCoeff, hp_mon.leadingCoeff, one_mul] at hlc
    have hr_eq : r = 1 := by
      rw [← hc.2, Polynomial.leadingCoeff_C] at hlc
      rw [← hc.2, ← hlc, map_one]
    rw [hr, hr_eq, mul_one]

private lemma multiset_prod_le_one {m : Multiset ℝ} (h0 : ∀ x ∈ m, 0 ≤ x)
    (h1 : ∀ x ∈ m, x ≤ 1) : m.prod ≤ 1 := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha0 : 0 ≤ a := h0 a (Multiset.mem_cons_self a s)
    have ha1 : a ≤ 1 := h1 a (Multiset.mem_cons_self a s)
    have hs0 : 0 ≤ s.prod :=
      Multiset.prod_nonneg fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx)
    have hs1 : s.prod ≤ 1 :=
      ih (fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ h1 x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.prod_cons]
    nlinarith

/-- **Pinch's conjecture**: if `a : ℝ` is a sparse, totally real algebraic integer, then every
nontrivial algebraic conjugate `z : ℂ` of `a` lies in `(0, 1)`. -/
theorem pinch_conjecture {a : ℝ} (ha_int : IsIntegral ℤ a) (ha_tr : IsTotallyReal a)
    (ha_sp : IsSparse a) {z : ℂ} (hz : IsNontrivialConjugate a z) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, (x : ℂ) = z := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨aStar, haStar_eq⟩ := (isTotallyReal_iff_exists_real a).mp ha_tr z hz.1
  have ha_not_Ioo : a ∉ Set.Ioo (0 : ℝ) 1 := by
    intro haIoo
    exact not_isSparse_of_exists_dPoly_eval_Ioo
      ⟨Polynomial.X, x_mem_dPoly, by simpa using haIoo⟩ ha_sp
  have ha_ne_0 : a ≠ 0 := by
    intro h0
    subst h0
    exact not_isNontrivialConjugate_intCast 0 z (by simpa only [Int.cast_zero] using hz)
  have ha_ne_1 : a ≠ 1 := by
    intro h1
    subst h1
    exact not_isNontrivialConjugate_intCast 1 z (by simpa only [Int.cast_one] using hz)
  have ha_not_Icc : a ∉ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨h0, h1⟩
    exact ha_not_Ioo ⟨lt_of_le_of_ne h0 ha_ne_0.symm, lt_of_le_of_ne h1 ha_ne_1⟩
  have haStar_Ioo : aStar ∈ Set.Ioo (0 : ℝ) 1 := by
    by_contra haStar_not_Ioo
    have haStar_ne_a : aStar ≠ a := by
      intro heq
      apply hz.2
      rw [← haStar_eq, heq]
    have haStar_min : Polynomial.aeval aStar (minpoly ℚ a) = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_zero, ← aeval_ofReal aStar (minpoly ℚ a), haStar_eq]
      exact hz.1
    have haStar_ne_0 : aStar ≠ 0 := by
      intro h0
      rw [h0] at haStar_min
      have h0_rat : (minpoly ℚ a).eval 0 = 0 := by
        apply (algebraMap ℚ ℝ).injective
        rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
        simpa using haStar_min
      have hdvd : (Polynomial.X : ℚ[X]) ∣ minpoly ℚ a :=
        Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0_rat)
      have hmin : (Polynomial.X : ℚ[X]) = minpoly ℚ a :=
        eq_of_monic_dvd_irreducible_monic Polynomial.monic_X (by simp)
          (minpoly.monic ha_int.tower_top) (minpoly.irreducible ha_int.tower_top) hdvd
      have ha_ev := minpoly.aeval ℚ a
      rw [← hmin, Polynomial.aeval_X] at ha_ev
      exact ha_ne_0 ha_ev
    have haStar_ne_1 : aStar ≠ 1 := by
      intro h1
      rw [h1] at haStar_min
      have h1_rat : (minpoly ℚ a).eval 1 = 0 := by
        apply (algebraMap ℚ ℝ).injective
        rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
        simpa using haStar_min
      have hdvd : (Polynomial.X - 1 : ℚ[X]) ∣ minpoly ℚ a :=
        Polynomial.dvd_iff_isRoot.mpr h1_rat
      have hdeg1 : 0 < (Polynomial.X - 1 : ℚ[X]).natDegree := by
        rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
        exact zero_lt_one
      have hmin : (Polynomial.X - 1 : ℚ[X]) = minpoly ℚ a :=
        eq_of_monic_dvd_irreducible_monic (Polynomial.monic_X_sub_C 1) hdeg1
          (minpoly.monic ha_int.tower_top) (minpoly.irreducible ha_int.tower_top) hdvd
      have ha_ev := minpoly.aeval ℚ a
      rw [← hmin, map_sub, Polynomial.aeval_X, map_one, sub_eq_zero] at ha_ev
      exact ha_ne_1 ha_ev
    have haStar_not_Icc : aStar ∉ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨h0, h1⟩
      exact haStar_not_Ioo ⟨lt_of_le_of_ne h0 haStar_ne_0.symm, lt_of_le_of_ne h1 haStar_ne_1⟩
    let K : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ {a}
    have hK_comp : IsCompact K := isCompact_Icc.union isCompact_singleton
    have h0K : (0 : ℝ) ∈ K := Set.mem_union_left {a} (Set.left_mem_Icc.mpr zero_le_one)
    have h1K : (1 : ℝ) ∈ K := Set.mem_union_left {a} (Set.right_mem_Icc.mpr zero_le_one)
    have hdK : Real.transfiniteDiameter K < 1 := transfiniteDiameter_Icc_insert_lt_one a
    have haStar_not_K : aStar ∉ K := by
      rintro (hIcc | rfl)
      · exact haStar_not_Icc hIcc
      · exact haStar_ne_a rfl
    have hJ0 : Polynomial.conjugateClosedIntegers K = ({0, 1} : Set ℝ) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro α hα
        obtain ⟨hαK, hα_int, hα_conj⟩ := Polynomial.mem_conjugateClosedIntegers_iff.mp hα
        have ha_not_root : Polynomial.aeval a (minpoly ℚ α) ≠ 0 := by
          intro hroot
          have hdvd : minpoly ℚ a ∣ minpoly ℚ α := minpoly.dvd ℚ a hroot
          have hmin_eq : minpoly ℚ a = minpoly ℚ α :=
            eq_of_monic_dvd_irreducible_monic (minpoly.monic ha_int.tower_top)
              (minpoly.natDegree_pos ha_int.tower_top)
              (minpoly.monic hα_int.tower_top) (minpoly.irreducible hα_int.tower_top) hdvd
          have hz_root : Polynomial.aeval z (minpoly ℚ α) = 0 := hmin_eq ▸ hz.1
          obtain ⟨y, hyK, hyz⟩ := hα_conj z hz_root
          have hy_eq : y = aStar := Complex.ofReal_injective (hyz.trans haStar_eq.symm)
          exact haStar_not_K (hy_eq ▸ hyK)
        let M : ℤ[X] := minpoly ℤ α
        have hM_mon : M.Monic := minpoly.monic hα_int
        have hM_rat : M.map (algebraMap ℤ ℚ) = minpoly ℚ α :=
          (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int).symm
        by_cases hM0 : M.coeff 0 = 0
        · have hmin0 : (minpoly ℚ α).coeff 0 = 0 := by
            rw [← hM_rat, Polynomial.coeff_map, hM0, map_zero]
          have hdvd : (Polynomial.X : ℚ[X]) ∣ minpoly ℚ α := Polynomial.X_dvd_iff.mpr hmin0
          have hmin : (Polynomial.X : ℚ[X]) = minpoly ℚ α :=
            eq_of_monic_dvd_irreducible_monic Polynomial.monic_X (by simp)
              (minpoly.monic hα_int.tower_top) (minpoly.irreducible hα_int.tower_top) hdvd
          have hα_ev := minpoly.aeval ℚ α
          rw [← hmin, Polynomial.aeval_X] at hα_ev
          exact Or.inl hα_ev
        · let MC : ℂ[X] := M.map (algebraMap ℤ ℂ)
          have hMC_mon : MC.Monic := hM_mon.map (algebraMap ℤ ℂ)
          have hMC_ne : MC ≠ 0 := hMC_mon.ne_zero
          have hMC_splits : MC.Splits := IsAlgClosed.splits MC
          have hroots_Icc : ∀ w ∈ MC.roots, ∃ y ∈ Set.Icc (0 : ℝ) 1, (y : ℂ) = w := by
            intro w hw
            have hw_MC : MC.eval w = 0 := (Polynomial.mem_roots hMC_ne).mp hw
            have hw_M : Polynomial.aeval w M = 0 := by
              simpa [MC, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hw_MC
            have hw_min : Polynomial.aeval w (minpoly ℚ α) = 0 := by
              rw [← hM_rat, Polynomial.aeval_def, Polynomial.eval₂_map,
                ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
              simpa [Polynomial.aeval_def] using hw_M
            obtain ⟨y, hyK, hyw⟩ := hα_conj w hw_min
            rcases hyK with hyIcc | hya
            · exact ⟨y, hyIcc, hyw⟩
            · have hy_eq : y = a := hya
              exfalso
              apply ha_not_root
              apply Complex.ofReal_injective
              rw [Complex.ofReal_zero, ← aeval_ofReal a (minpoly ℚ α), ← hy_eq, hyw]
              exact hw_min
          have hroots_norm_le : ∀ w ∈ MC.roots, ‖w‖ ≤ 1 := by
            intro w hw
            obtain ⟨y, hyIcc, rfl⟩ := hroots_Icc w hw
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hyIcc.1]
            exact hyIcc.2
          have hprod_ge : 1 ≤ (MC.roots.map norm).prod := by
            have hcoeff0 : MC.coeff 0 = (-1) ^ MC.natDegree * MC.roots.prod :=
              hMC_splits.coeff_zero_eq_prod_roots_of_monic hMC_mon
            have hnorm_coeff : ‖MC.coeff 0‖ = (MC.roots.map norm).prod := by
              rw [hcoeff0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                Multiset.norm_prod]
            have hMC0_eq : MC.coeff 0 = ((M.coeff 0 : ℤ) : ℂ) := by
              simp [MC]
            have hM0_abs : (1 : ℤ) ≤ |M.coeff 0| := Int.one_le_abs hM0
            have h1_le : (1 : ℝ) ≤ ‖MC.coeff 0‖ := by
              rw [hMC0_eq, Complex.norm_intCast]
              exact_mod_cast hM0_abs
            linarith
          have hroots_norm_eq : ∀ w ∈ MC.roots, ‖w‖ = 1 := by
            intro w hw
            by_contra hne1
            have hlt1 : ‖w‖ < 1 := lt_of_le_of_ne (hroots_norm_le w hw) hne1
            have hprod_erase : (MC.roots.map norm).prod =
                ‖w‖ * ((MC.roots.erase w).map norm).prod := by
              conv_lhs => rw [← Multiset.cons_erase hw, Multiset.map_cons, Multiset.prod_cons]
            have herase_le : ((MC.roots.erase w).map norm).prod ≤ 1 := by
              refine multiset_prod_le_one (fun r hr ↦ ?_) (fun r hr ↦ ?_)
              · obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hr
                exact norm_nonneg u
              · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hr
                exact hroots_norm_le u (Multiset.mem_of_mem_erase hu)
            have herase_nn : 0 ≤ ((MC.roots.erase w).map norm).prod :=
              Multiset.prod_nonneg fun r hr ↦ by
                obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hr
                exact norm_nonneg u
            have hprod_lt : (MC.roots.map norm).prod < 1 := by
              rw [hprod_erase]
              nlinarith [norm_nonneg w, hlt1, herase_nn, herase_le]
            linarith
          have hα_root : (α : ℂ) ∈ MC.roots := by
            rw [Polynomial.mem_roots hMC_ne, Polynomial.IsRoot.def]
            have hα_M : Polynomial.aeval (α : ℂ) M = 0 := by
              rw [aeval_ofReal α M, minpoly.aeval ℤ α, Complex.ofReal_zero]
            simpa [MC, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα_M
          obtain ⟨y, hyIcc, hyα⟩ := hroots_Icc (α : ℂ) hα_root
          have hα_eq_y : α = y := Complex.ofReal_injective hyα.symm
          have hα_norm : ‖(α : ℂ)‖ = 1 := hroots_norm_eq (α : ℂ) hα_root
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hα_eq_y ▸ hyIcc.1)] at hα_norm
          exact Or.inr hα_norm
      · rintro x (rfl | rfl)
        · exact Polynomial.zero_mem_conjugateClosedIntegers_of_mem h0K
        · exact Polynomial.one_mem_conjugateClosedIntegers_of_mem h1K
    obtain ⟨Q, hQ0, hQ1, hQK⟩ := exists_intPoly_eval_Ioo_on_compact_diff hK_comp h0K h1K hdK hJ0
    have hQIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        0 < Polynomial.aeval x Q ∧ Polynomial.aeval x Q < 1 := by
      intro x hx
      refine hQK x ⟨Set.mem_union_left {a} ⟨hx.1.le, hx.2.le⟩, ?_⟩
      rintro (rfl | rfl)
      · exact (lt_irrefl (0 : ℝ)) hx.1
      · exact (lt_irrefl (1 : ℝ)) hx.2
    have hQD : Q ∈ DPoly := mem_dPoly_of_eval_Ioo (Or.inl hQ0) (Or.inl hQ1) hQIoo
    have ha_diff : a ∈ K \ ({0, 1} : Set ℝ) := by
      refine ⟨Set.mem_union_right _ rfl, ?_⟩
      rintro (rfl | rfl)
      · exact ha_ne_0 rfl
      · exact ha_ne_1 rfl
    exact not_isSparse_of_exists_dPoly_eval_Ioo ⟨Q, hQD, hQK a ha_diff⟩ ha_sp
  exact ⟨aStar, haStar_Ioo, haStar_eq⟩

/-- Coordinate form of Pinch's conjecture: under the hypotheses of `pinch_conjecture`, every
nontrivial algebraic conjugate `z` of `a` satisfies `z.im = 0` and `z.re ∈ (0, 1)`. -/
theorem pinch_conjecture_re {a : ℝ} (ha_int : IsIntegral ℤ a) (ha_tr : IsTotallyReal a)
    (ha_sp : IsSparse a) {z : ℂ} (hz : IsNontrivialConjugate a z) :
    z.im = 0 ∧ z.re ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨x, hx, rfl⟩ := pinch_conjecture ha_int ha_tr ha_sp hz
  exact ⟨Complex.ofReal_im x, hx⟩

end PinchConjecture

section Witnesses

private lemma isSparse_of_finite_inter_Icc {a : ℝ}
    (h : ∀ M : ℝ, (DSet a ∩ Set.Icc (-M) M).Finite) : IsSparse a := by
  intro x hacc
  let M : ℝ := |x| + 1
  have hfin := h M
  let F : Finset ℝ := hfin.toFinset.erase x
  by_cases hF : F.Nonempty
  · let D : Finset ℝ := F.image (fun y ↦ |y - x|)
    have hD_ne : D.Nonempty := hF.image _
    let δ : ℝ := D.min' hD_ne
    have hδ_pos : 0 < δ := by
      obtain ⟨y, hyF, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD_ne)
      change 0 < D.min' hD_ne
      rw [← hy_eq, abs_pos, sub_ne_zero]
      exact (Finset.mem_erase.mp hyF).1
    let ε : ℝ := min 1 δ
    have hε_pos : 0 < ε := lt_min zero_lt_one hδ_pos
    obtain ⟨y, ⟨hy_ball, hy_D⟩, hy_ne⟩ :=
      accPt_iff_nhds.mp hacc (Metric.ball x ε) (Metric.ball_mem_nhds x hε_pos)
    rw [Metric.mem_ball, Real.dist_eq] at hy_ball
    have hy_lt1 : |y - x| < 1 := lt_of_lt_of_le hy_ball (min_le_left 1 δ)
    have hy_ltδ : |y - x| < δ := lt_of_lt_of_le hy_ball (min_le_right 1 δ)
    have hy_Icc : y ∈ Set.Icc (-M) M := by
      have hy_abs : |y| ≤ M := by
        calc |y| = |(y - x) + x| := by ring_nf
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ ≤ 1 + |x| := add_le_add hy_lt1.le le_rfl
          _ = M := by simp [M, add_comm]
      exact abs_le.mp hy_abs
    have hyF : y ∈ F := Finset.mem_erase.mpr ⟨hy_ne, hfin.mem_toFinset.mpr ⟨hy_D, hy_Icc⟩⟩
    have hδ_le : δ ≤ |y - x| := Finset.min'_le D |y - x| (Finset.mem_image_of_mem _ hyF)
    linarith
  · obtain ⟨y, ⟨hy_ball, hy_D⟩, hy_ne⟩ :=
      accPt_iff_nhds.mp hacc (Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    rw [Metric.mem_ball, Real.dist_eq] at hy_ball
    have hy_Icc : y ∈ Set.Icc (-M) M := by
      have hy_abs : |y| ≤ M := by
        calc |y| = |(y - x) + x| := by ring_nf
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ ≤ 1 + |x| := add_le_add hy_ball.le le_rfl
          _ = M := by simp [M, add_comm]
      exact abs_le.mp hy_abs
    have hyF : y ∈ F := Finset.mem_erase.mpr ⟨hy_ne, hfin.mem_toFinset.mpr ⟨hy_D, hy_Icc⟩⟩
    exact hF ⟨y, hyF⟩

/-- For any `n : ℤ`, the set of integer reals `Set.range (Int.cast : ℤ → ℝ)` is `n`-convex. -/
theorem isAConvex_range_intCast (n : ℤ) :
    IsAConvex (n : ℝ) (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [isAConvex_real_iff]
  rintro x ⟨k, rfl⟩ y ⟨m, rfl⟩
  refine ⟨n * k + (1 - n) * m, ?_⟩
  push_cast
  ring

/-- Rational integers are sparse parameters for `$a$-convexity$`. -/
theorem isSparse_intCast (n : ℤ) : IsSparse (n : ℝ) := by
  refine isSparse_of_finite_inter_Icc fun M ↦ ?_
  have hsub_range : DSet (n : ℝ) ⊆ Set.range (Int.cast : ℤ → ℝ) := by
    rw [DSet_eq_aConvexHull]
    refine aConvexHull_minimal ?_ (isAConvex_range_intCast n)
    rintro x (rfl | rfl)
    · exact ⟨0, Int.cast_zero⟩
    · exact ⟨1, Int.cast_one⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max M 0)
  let S : Finset ℝ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (Int.cast : ℤ → ℝ)
  refine S.finite_toSet.subset ?_
  intro y ⟨hyD, hyM⟩
  obtain ⟨k, rfl⟩ := hsub_range hyD
  have hk_abs : |(k : ℝ)| ≤ M := abs_le.mpr hyM
  have hk_le : |(k : ℝ)| ≤ (N : ℝ) := hk_abs.trans ((le_max_left M 0).trans hN)
  have hk_int : |k| ≤ (N : ℤ) := by exact_mod_cast hk_le
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨k, Finset.mem_Icc.mpr (abs_le.mp hk_int), rfl⟩)

/-- Every rational integer satisfies all standing hypotheses of Pinch's conjecture. -/
theorem intCast_witness (n : ℤ) :
    IsIntegral ℤ (n : ℝ) ∧ IsTotallyReal (n : ℝ) ∧ IsSparse (n : ℝ) :=
  ⟨⟨Polynomial.X - Polynomial.C n, Polynomial.monic_X_sub_C n, by simp⟩,
    isTotallyReal_intCast n, isSparse_intCast n⟩

/-- Concrete integer witness `a = 2` satisfying all standing hypotheses of Pinch's conjecture. -/
theorem two_witness :
    IsIntegral ℤ (2 : ℝ) ∧ IsTotallyReal (2 : ℝ) ∧ IsSparse (2 : ℝ) := by
  simpa using intCast_witness 2

private lemma goldenSq_eq : ((3 + Real.sqrt 5) / 2) ^ 2 - 3 * ((3 + Real.sqrt 5) / 2) + 1 = 0 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma goldenSq_conj_eq :
    ((3 - Real.sqrt 5) / 2) ^ 2 - 3 * ((3 - Real.sqrt 5) / 2) + 1 = 0 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma goldenSq_conj_mem_Ioo : (3 - Real.sqrt 5) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hgt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma goldenSq_poly_irreducible :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ) * Polynomial.X + 1) := by
  let Q : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (3 : ℚ) * Polynomial.X + 1
  have hdeg_lt : (-Polynomial.C (3 : ℚ) * Polynomial.X + 1 : ℚ[X]).degree <
      (Polynomial.X ^ 2 : ℚ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_add_le _ _).trans_lt ?_
    have h1 : (-Polynomial.C (3 : ℚ) * Polynomial.X : ℚ[X]).degree ≤ 1 := by
      rw [neg_mul, Polynomial.degree_neg]
      exact (Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
    exact max_lt (h1.trans_lt (by norm_num)) (Polynomial.degree_one_le.trans_lt (by norm_num))
  have hQ_eq : Q = Polynomial.X ^ 2 + (-Polynomial.C (3 : ℚ) * Polynomial.X + 1) := by ring
  have hQ_deg : Q.natDegree = 2 := by
    rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  have hQ_mon : Q.Monic := by
    rw [hQ_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  have hno_root : ∀ r : ℚ, Q.eval r ≠ 0 := by
    intro r hr
    have hr' : r ^ 2 - 3 * r + 1 = 0 := by simpa [Q] using hr
    have hsq : (2 * r - 3) ^ 2 = 5 := by linarith
    have hreal : ((2 * r - 3 : ℚ) : ℝ) ^ 2 = (5 : ℝ) := by exact_mod_cast hsq
    have hsqrt : Real.sqrt 5 = ↑|2 * r - 3| := by
      rw [← hreal, Real.sqrt_sq_eq_abs]
      push_cast
      rfl
    have hirr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide)
    exact hirr ⟨|2 * r - 3|, hsqrt.symm⟩
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    change Q.natDegree = 0 at hdeg0
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpq
      exact hQ_mon.ne_zero hpq
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpq
      exact hQ_mon.ne_zero hpq
    have hdeg_sum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hQ_deg]
    by_cases hpu : IsUnit p
    · exact Or.inl hpu
    · by_cases hqu : IsUnit q
      · exact Or.inr hqu
      · have hp_pos : 0 < p.natDegree := by
          by_contra h0
          have hp_deg0 : p.natDegree = 0 := by omega
          exact hpu ((Polynomial.isUnit_iff_degree_eq_zero).mpr
            ((Polynomial.degree_eq_natDegree hp0).trans (by simp [hp_deg0])))
        have hq_pos : 0 < q.natDegree := by
          by_contra h0
          have hq_deg0 : q.natDegree = 0 := by omega
          exact hqu ((Polynomial.isUnit_iff_degree_eq_zero).mpr
            ((Polynomial.degree_eq_natDegree hq0).trans (by simp [hq_deg0])))
        have hp_deg1 : p.natDegree = 1 := by omega
        have hp_form : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one hp_deg1.le
        have hp1_ne : p.coeff 1 ≠ 0 := by
          rw [← hp_deg1]
          exact Polynomial.leadingCoeff_ne_zero.mpr hp0
        let r : ℚ := -p.coeff 0 / p.coeff 1
        have hpr : p.eval r = 0 := by
          conv_lhs => rw [hp_form]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            r]
          field_simp [hp1_ne]
          ring
        have hQr : Q.eval r = 0 := by
          change Q = p * q at hpq
          rw [hpq, Polynomial.eval_mul, hpr, zero_mul]
        exact False.elim (hno_root r hQr)

private lemma goldenSq_minpoly :
    minpoly ℚ ((3 + Real.sqrt 5) / 2) =
      Polynomial.X ^ 2 - Polynomial.C (3 : ℚ) * Polynomial.X + 1 := by
  let Q : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (3 : ℚ) * Polynomial.X + 1
  have hQ_mon : Q.Monic := by
    have hQ_eq : Q = Polynomial.X ^ 2 + (-Polynomial.C (3 : ℚ) * Polynomial.X + 1) := by ring
    have hdeg_lt : (-Polynomial.C (3 : ℚ) * Polynomial.X + 1 : ℚ[X]).degree <
        (Polynomial.X ^ 2 : ℚ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt ?_
      have h1 : (-Polynomial.C (3 : ℚ) * Polynomial.X : ℚ[X]).degree ≤ 1 := by
        rw [neg_mul, Polynomial.degree_neg]
        exact (Polynomial.degree_mul_le _ _).trans
          (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
      exact max_lt (h1.trans_lt (by norm_num)) (Polynomial.degree_one_le.trans_lt (by norm_num))
    rw [hQ_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  have hQ_root : Polynomial.aeval ((3 + Real.sqrt 5) / 2) Q = 0 := by
    simp only [Q, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one]
    norm_num
    exact goldenSq_eq
  exact (minpoly.eq_of_irreducible_of_monic goldenSq_poly_irreducible hQ_root hQ_mon).symm

/-- The quadratic algebraic number `(3 + Real.sqrt 5) / 2` is an algebraic integer. -/
theorem goldenSq_isIntegral : IsIntegral ℤ ((3 + Real.sqrt 5) / 2) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (3 : ℤ) * Polynomial.X + 1, ?_, ?_⟩
  · have hQ_eq : (Polynomial.X ^ 2 - Polynomial.C (3 : ℤ) * Polynomial.X + 1 : ℤ[X]) =
        Polynomial.X ^ 2 + (-Polynomial.C (3 : ℤ) * Polynomial.X + 1) := by ring
    have hdeg_lt : (-Polynomial.C (3 : ℤ) * Polynomial.X + 1 : ℤ[X]).degree <
        (Polynomial.X ^ 2 : ℤ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt ?_
      have h1 : (-Polynomial.C (3 : ℤ) * Polynomial.X : ℤ[X]).degree ≤ 1 := by
        rw [neg_mul, Polynomial.degree_neg]
        exact (Polynomial.degree_mul_le _ _).trans
          (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)
      exact max_lt (h1.trans_lt (by norm_num)) (Polynomial.degree_one_le.trans_lt (by norm_num))
    rw [hQ_eq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  · change Polynomial.aeval ((3 + Real.sqrt 5) / 2)
      (Polynomial.X ^ 2 - Polynomial.C (3 : ℤ) * Polynomial.X + 1) = 0
    simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
    norm_num
    exact goldenSq_eq

/-- The quadratic algebraic integer `(3 + Real.sqrt 5) / 2` is totally real. -/
theorem goldenSq_isTotallyReal : IsTotallyReal ((3 + Real.sqrt 5) / 2) := by
  intro z hz
  rw [goldenSq_minpoly] at hz
  have hz' : z ^ 2 - 3 * z + 1 = 0 := by
    simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one] at hz
    norm_num at hz
    exact hz
  have hfac : (z - (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)) *
      (z - (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)) = 0 := by
    have hsum : (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) +
        (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) = 3 := by
      push_cast
      ring
    have hprod : (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) *
        (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) = 1 := by
      have hr : ((3 + Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) = 1 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      exact_mod_cast hr
    calc
      (z - (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)) * (z - (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ))
          = z ^ 2 - ((((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) +
              (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)) * z +
              (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) * (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by ring
      _ = z ^ 2 - 3 * z + 1 := by rw [hsum, hprod]
      _ = 0 := hz'
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [sub_eq_zero.mp h1]
    exact Complex.ofReal_im _
  · rw [sub_eq_zero.mp h2]
    exact Complex.ofReal_im _

private lemma aeval_goldenSq_conj_mem_Icc_of_mem_dPolySeq (n : ℕ) :
    ∀ {f : ℤ[X]}, f ∈ DPolySeq n →
      Polynomial.aeval ((3 - Real.sqrt 5) / 2) f ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero =>
    intro f hf
    rcases (mem_dPolySeq_zero_iff f).mp hf with rfl | rfl
    · simp
    · simp
  | succ n ih =>
    intro f hf
    obtain ⟨g, hg, h, hh, rfl⟩ := (mem_dPolySeq_succ_iff n f).mp hf
    have hg' := ih hg
    have hh' := ih hh
    have ht := goldenSq_conj_mem_Ioo
    simp only [map_add, map_mul, Polynomial.aeval_X, map_sub, map_one]
    exact ⟨by nlinarith [ht.1, ht.2, hg'.1, hh'.1], by nlinarith [ht.1, ht.2, hg'.2, hh'.2]⟩

private lemma aeval_goldenSq_conj_mem_Icc_of_mem_dPoly {f : ℤ[X]} (hf : f ∈ DPoly) :
    Polynomial.aeval ((3 - Real.sqrt 5) / 2) f ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨n, hn⟩ := (mem_dPoly_iff f).mp hf
  exact aeval_goldenSq_conj_mem_Icc_of_mem_dPolySeq n hn

private lemma goldenSq_pow_eq (k : ℕ) :
    ∃ m n : ℤ,
      ((3 + Real.sqrt 5) / 2) ^ k = (m : ℝ) + (n : ℝ) * ((3 + Real.sqrt 5) / 2) ∧
      ((3 - Real.sqrt 5) / 2) ^ k = (m : ℝ) + (n : ℝ) * ((3 - Real.sqrt 5) / 2) := by
  induction k with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨m, n, hm, hn⟩ := ih
    have ha0 : ((3 + Real.sqrt 5) / 2) ^ 2 = 3 * ((3 + Real.sqrt 5) / 2) - 1 := by
      linarith [goldenSq_eq]
    have ha0' : ((3 - Real.sqrt 5) / 2) ^ 2 = 3 * ((3 - Real.sqrt 5) / 2) - 1 := by
      linarith [goldenSq_conj_eq]
    refine ⟨-n, m + 3 * n, ?_, ?_⟩
    · calc
        ((3 + Real.sqrt 5) / 2) ^ (k + 1)
            = ((3 + Real.sqrt 5) / 2) ^ k * ((3 + Real.sqrt 5) / 2) := pow_succ _ k
        _ = ((m : ℝ) + (n : ℝ) * ((3 + Real.sqrt 5) / 2)) * ((3 + Real.sqrt 5) / 2) := by rw [hm]
        _ = (m : ℝ) * ((3 + Real.sqrt 5) / 2) + (n : ℝ) * ((3 + Real.sqrt 5) / 2) ^ 2 := by ring
        _ = (m : ℝ) * ((3 + Real.sqrt 5) / 2) +
              (n : ℝ) * (3 * ((3 + Real.sqrt 5) / 2) - 1) := by rw [ha0]
        _ = ((-n : ℤ) : ℝ) + ((m + 3 * n : ℤ) : ℝ) * ((3 + Real.sqrt 5) / 2) := by
              push_cast
              ring
    · calc
        ((3 - Real.sqrt 5) / 2) ^ (k + 1)
            = ((3 - Real.sqrt 5) / 2) ^ k * ((3 - Real.sqrt 5) / 2) := pow_succ _ k
        _ = ((m : ℝ) + (n : ℝ) * ((3 - Real.sqrt 5) / 2)) * ((3 - Real.sqrt 5) / 2) := by rw [hn]
        _ = (m : ℝ) * ((3 - Real.sqrt 5) / 2) + (n : ℝ) * ((3 - Real.sqrt 5) / 2) ^ 2 := by ring
        _ = (m : ℝ) * ((3 - Real.sqrt 5) / 2) +
              (n : ℝ) * (3 * ((3 - Real.sqrt 5) / 2) - 1) := by rw [ha0']
        _ = ((-n : ℤ) : ℝ) + ((m + 3 * n : ℤ) : ℝ) * ((3 - Real.sqrt 5) / 2) := by
              push_cast
              ring

private lemma aeval_goldenSq_eq_int_add_int_mul (f : ℤ[X]) :
    ∃ m n : ℤ,
      Polynomial.aeval ((3 + Real.sqrt 5) / 2) f =
        (m : ℝ) + (n : ℝ) * ((3 + Real.sqrt 5) / 2) ∧
      Polynomial.aeval ((3 - Real.sqrt 5) / 2) f =
        (m : ℝ) + (n : ℝ) * ((3 - Real.sqrt 5) / 2) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨mp, np, hp, hp'⟩ := ihp
    obtain ⟨mq, nq, hq, hq'⟩ := ihq
    refine ⟨mp + mq, np + nq, ?_, ?_⟩
    · rw [map_add, hp, hq]
      push_cast
      ring
    · rw [map_add, hp', hq']
      push_cast
      ring
  | monomial k c =>
    obtain ⟨u, v, hu, hv⟩ := goldenSq_pow_eq k
    refine ⟨c * u, c * v, ?_, ?_⟩
    · simp only [Polynomial.aeval_monomial, eq_intCast, hu]
      push_cast
      ring
    · simp only [Polynomial.aeval_monomial, eq_intCast, hv]
      push_cast
      ring

/-- The quadratic algebraic integer `(3 + Real.sqrt 5) / 2` is sparse. -/
theorem goldenSq_isSparse : IsSparse ((3 + Real.sqrt 5) / 2) := by
  refine isSparse_of_finite_inter_Icc fun M ↦ ?_
  let a₀ : ℝ := (3 + Real.sqrt 5) / 2
  let K₀ : ℝ := max M 0
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (K₀ + 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (K₀ + (N₁ : ℝ) * |a₀|)
  let S : Finset ℝ :=
    ((Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ)) ×ˢ (Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ))).image
      fun p : ℤ × ℤ ↦ (p.1 : ℝ) + (p.2 : ℝ) * a₀
  refine S.finite_toSet.subset ?_
  rintro y ⟨⟨f, hf, rfl⟩, hyM⟩
  have hy_abs : |Polynomial.aeval a₀ f| ≤ K₀ := (abs_le.mpr hyM).trans (le_max_left M 0)
  have hy'_Icc := aeval_goldenSq_conj_mem_Icc_of_mem_dPoly hf
  have hy'_abs : |Polynomial.aeval ((3 - Real.sqrt 5) / 2) f| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hy'_Icc.1], hy'_Icc.2⟩
  obtain ⟨m, n, hm, hn⟩ := aeval_goldenSq_eq_int_add_int_mul f
  have hdiff : Polynomial.aeval a₀ f - Polynomial.aeval ((3 - Real.sqrt 5) / 2) f =
      (n : ℝ) * Real.sqrt 5 := by
    dsimp [a₀]
    rw [hm, hn]
    ring
  have hsqrt5_ge1 : (1 : ℝ) ≤ Real.sqrt 5 := by
    have : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hn_le : |(n : ℝ)| ≤ (N₁ : ℝ) := by
    calc |(n : ℝ)| = |(n : ℝ)| * 1 := (mul_one _).symm
      _ ≤ |(n : ℝ)| * Real.sqrt 5 :=
          mul_le_mul_of_nonneg_left hsqrt5_ge1 (abs_nonneg _)
      _ = |(n : ℝ) * Real.sqrt 5| := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt 5)]
      _ = |Polynomial.aeval a₀ f - Polynomial.aeval ((3 - Real.sqrt 5) / 2) f| := by rw [← hdiff]
      _ ≤ |Polynomial.aeval a₀ f| + |Polynomial.aeval ((3 - Real.sqrt 5) / 2) f| :=
          abs_sub _ _
      _ ≤ K₀ + 1 := add_le_add hy_abs hy'_abs
      _ ≤ (N₁ : ℝ) := hN₁
  have hm_le : |(m : ℝ)| ≤ (N₂ : ℝ) := by
    calc |(m : ℝ)| = |Polynomial.aeval a₀ f - (n : ℝ) * a₀| := by
          dsimp [a₀]
          rw [hm]
          ring_nf
      _ ≤ |Polynomial.aeval a₀ f| + |(n : ℝ) * a₀| := abs_sub _ _
      _ = |Polynomial.aeval a₀ f| + |(n : ℝ)| * |a₀| := by rw [abs_mul]
      _ ≤ K₀ + (N₁ : ℝ) * |a₀| :=
          add_le_add hy_abs (mul_le_mul_of_nonneg_right hn_le (abs_nonneg _))
      _ ≤ (N₂ : ℝ) := hN₂
  have hn_int : |n| ≤ (N₁ : ℤ) := by exact_mod_cast hn_le
  have hm_int : |m| ≤ (N₂ : ℤ) := by exact_mod_cast hm_le
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m, n), ?_, hm.symm⟩)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hm_int),
    Finset.mem_Icc.mpr (abs_le.mp hn_int)⟩

/-- The conjugate `((3 - Real.sqrt 5) / 2 : ℝ) : ℂ` is a nontrivial algebraic conjugate of
`(3 + Real.sqrt 5) / 2`. -/
theorem goldenSq_isNontrivialConjugate :
    IsNontrivialConjugate ((3 + Real.sqrt 5) / 2) (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [goldenSq_minpoly]
    simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
    norm_num
    have hc : ((3 - (Real.sqrt 5 : ℂ)) / 2) ^ 2 - 3 * ((3 - (Real.sqrt 5 : ℂ)) / 2) + 1 =
        ((((3 - Real.sqrt 5) / 2) ^ 2 - 3 * ((3 - Real.sqrt 5) / 2) + 1 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc, goldenSq_conj_eq, Complex.ofReal_zero]
  · intro heq
    have hr := Complex.ofReal_injective heq
    have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith

/-- Non-degenerate application of `pinch_conjecture` to the quadratic algebraic integer
`a₀ = (3 + Real.sqrt 5) / 2` and its nontrivial conjugate `z₀ = (3 - Real.sqrt 5) / 2`. -/
theorem goldenSq_pinch_witness :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, (x : ℂ) = (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) :=
  pinch_conjecture goldenSq_isIntegral goldenSq_isTotallyReal goldenSq_isSparse
    goldenSq_isNontrivialConjugate

end Witnesses

end Papers.arxiv_2609_30771
