module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianna Hambardzumyan, Konstantin Myasnikov,
   Artur Riazanov, Morgan Shirley, and Adi Shraibman, "Spiky Rank and Its Applications to Rigidity
   and Circuits", lipics-icalp-2026-106, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.106.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_icalp_2026_106.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sign Patterns, Random Boolean Matrices, and Sign Spiky Rank (Sections 3.1 & 7)

This module proves the sign-pattern counting bounds and their consequences unconditionally under
standard Lean axioms (via perturbed affine Bézout + coercivity on connected components):

- **Perturbed Affine Bézout (`card_commonZeros_le_prod_deg`)**: Over any field `K`, a polynomial
  system `f_i = c_i X_i^{d_i} + r_i` (`c_i ≠ 0`, `deg r_i < d_i`) in `ℓ` variables has at most
  `∏ d_i` common zeros.
- **Strict Sign-Pattern Bound (`card_strictSignPatterns_le`)**: `m` real polynomials of total
  degree `≤ k` in `ℓ` variables realize at most `2 * (2 * (m * k / 2) + 1)^ℓ` strict sign patterns.
- **Lemma 23 (`card_signMatrix_signSpikyRank_le`)**: For all `N ≥ 1` and `r ≤ N / 2`, the number
  of `N × N` sign matrices of sign spiky rank at most `r` is at most `N^(6 r N)`.
- **Theorem 24 / Theorem 6 (`card_signMatrix_signSpikyRank_ge`,
  `prob_signMatrix_signSpikyRank_ge`, `exists_signMatrix_signSpikyRank_ge`)**: For all `N ≥ 2`,
  at least a `1 - 2^(-N² / 2)` fraction of `N × N` sign matrices have
  `spr_±(M) ≥ N / (12 log₂ N)` (and similarly for `spr(M)`).
- **VC-dimension bound & Proposition 42 (`signSpikyRank_ge_of_shatters`,
  `signSpikyRank_innerProduct_ge`, `signSpikyRank_disjointness_ge`)**: Any matrix shattering `k ≥ 2`
  rows has `spr_±(M) ≥ k / (12 log₂ k)`; in particular `spr_±(IP_n), spr_±(DISJ_n) ≥ n/(12 log₂ n)`.
-/

public section

namespace Papers.lipics_icalp_2026_106

open Matrix
open scoped BigOperators Matrix

section PerturbedBezout

/-- **Perturbed Affine Bézout Theorem**: Over any field `K`, if `f : Fin ℓ → MvPolynomial (Fin ℓ) K`
has the form `f i = C (c i) * (X i)^(d i) + r i` with `c i ≠ 0` and `(r i).totalDegree < d i`, then
any finite set `S ⊆ K^ℓ` of common zeros of `f` has cardinality at most `∏ i, d i`. -/
theorem card_commonZeros_le_prod_deg {ℓ : ℕ} {K : Type*} [Field K]
    (d : Fin ℓ → ℕ) (f : Fin ℓ → MvPolynomial (Fin ℓ) K)
    (hf : ∀ i : Fin ℓ, ∃ (c : K) (r : MvPolynomial (Fin ℓ) K),
      c ≠ 0 ∧ r.totalDegree < d i ∧
      f i = MvPolynomial.C c * (MvPolynomial.X i) ^ (d i) + r)
    (S : Finset (Fin ℓ → K))
    (hS : ∀ x ∈ S, ∀ i : Fin ℓ, MvPolynomial.eval x (f i) = 0) :
    S.card ≤ ∏ i : Fin ℓ, d i := by
  classical
  let I : Ideal (MvPolynomial (Fin ℓ) K) := Ideal.span (Set.range f)
  let Box : Finset (Fin ℓ → ℕ) := Fintype.piFinset fun i : Fin ℓ => Finset.range (d i)
  let monomOf : (Fin ℓ → ℕ) → MvPolynomial (Fin ℓ) K := fun e =>
    ∏ i : Fin ℓ, (MvPolynomial.X i : MvPolynomial (Fin ℓ) K) ^ (e i)
  let W : Submodule K (MvPolynomial (Fin ℓ) K) :=
    Submodule.span K (Box.image monomOf : Set (MvPolynomial (Fin ℓ) K))
  -- Step 1: Every polynomial reduces modulo `I` into `W`.
  have hred : ∀ (N : ℕ) (p : MvPolynomial (Fin ℓ) K),
      p.totalDegree ≤ N → ∃ w ∈ W, p - w ∈ I := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro p hpdeg
      -- Reduce each monomial `s ∈ p.support` independently.
      have hmon : ∀ s : Fin ℓ →₀ ℕ, s.sum (fun _ k => k) ≤ N →
          ∃ w ∈ W, MvPolynomial.monomial s (1 : K) - w ∈ I := by
        intro s hsdeg
        by_cases hbox : ∀ i : Fin ℓ, s i < d i
        · have hemem : (fun i => s i) ∈ Box := by
            simp only [Box, Fintype.mem_piFinset, Finset.mem_range]
            exact hbox
          have hmeq : MvPolynomial.monomial s (1 : K) = monomOf (fun i => s i) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          refine ⟨MvPolynomial.monomial s (1 : K), ?_, by simp⟩
          rw [hmeq]
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem monomOf hemem))
        · push Not at hbox
          rcases hbox with ⟨i₀, hi₀⟩
          rcases hf i₀ with ⟨c, r, hc, hrdeg, hfi₀⟩
          let s' : Fin ℓ →₀ ℕ := s - Finsupp.single i₀ (d i₀)
          have hs_eq : s' + Finsupp.single i₀ (d i₀) = s := by
            ext j
            simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hj : i₀ = j
            · subst hj; simp [Nat.sub_add_cancel hi₀]
            · simp [hj]
          let q : MvPolynomial (Fin ℓ) K := MvPolynomial.monomial s' (1 : K)
          have hqmul : q * (MvPolynomial.X i₀ : MvPolynomial (Fin ℓ) K) ^ (d i₀) =
              MvPolynomial.monomial s (1 : K) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hs_eq]
          have hsplit : MvPolynomial.monomial s (1 : K) =
              MvPolynomial.C c⁻¹ * q * f i₀ + (-(MvPolynomial.C c⁻¹ * q * r)) := by
            rw [hfi₀, ← hqmul]
            have hcc : MvPolynomial.C c⁻¹ * MvPolynomial.C c = (1 : MvPolynomial (Fin ℓ) K) := by
              rw [← map_mul, inv_mul_cancel₀ hc, map_one]
            calc q * (MvPolynomial.X i₀) ^ d i₀
                = 1 * (q * (MvPolynomial.X i₀) ^ d i₀) := (one_mul _).symm
              _ = (MvPolynomial.C c⁻¹ * MvPolynomial.C c) * (q * (MvPolynomial.X i₀) ^ d i₀) := by
                  rw [hcc]
              _ = MvPolynomial.C c⁻¹ * q * (MvPolynomial.C c * (MvPolynomial.X i₀) ^ d i₀ + r) +
                    -(MvPolynomial.C c⁻¹ * q * r) := by ring
          have hs'_sum : s'.sum (fun _ k => k) + d i₀ = s.sum (fun _ k => k) := by
            rw [← hs_eq, Finsupp.sum_fintype _ _ (fun _ => rfl),
              Finsupp.sum_fintype _ _ (fun _ => rfl)]
            simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
            rw [Finset.sum_ite_eq Finset.univ i₀]
            simp
          have hqdeg : q.totalDegree ≤ s'.sum (fun _ k => k) := by
            rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
          have hneg_deg : (-(MvPolynomial.C c⁻¹ * q * r)).totalDegree =
              (MvPolynomial.C c⁻¹ * q * r).totalDegree := by
            have hsup : (-(MvPolynomial.C c⁻¹ * q * r)).support =
                (MvPolynomial.C c⁻¹ * q * r).support := by
              ext m; simp [MvPolynomial.mem_support_iff]
            rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsup]
          have hrem_deg : (-(MvPolynomial.C c⁻¹ * q * r)).totalDegree < N := by
            rw [hneg_deg]
            calc (MvPolynomial.C c⁻¹ * q * r).totalDegree
                ≤ (MvPolynomial.C c⁻¹ * q).totalDegree + r.totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
              _ ≤ ((MvPolynomial.C c⁻¹).totalDegree + q.totalDegree) + r.totalDegree :=
                  Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
              _ = q.totalDegree + r.totalDegree := by simp
              _ < s'.sum (fun _ k => k) + d i₀ := Nat.add_lt_add_of_le_of_lt hqdeg hrdeg
              _ = s.sum (fun _ k => k) := hs'_sum
              _ ≤ N := hsdeg
          rcases ih _ hrem_deg (-(MvPolynomial.C c⁻¹ * q * r)) le_rfl with ⟨w, hwW, hwI⟩
          refine ⟨w, hwW, ?_⟩
          have hmem1 : MvPolynomial.C c⁻¹ * q * f i₀ ∈ I :=
            Ideal.mul_mem_left I _ (Ideal.subset_span ⟨i₀, rfl⟩)
          have hsub_eq : MvPolynomial.monomial s (1 : K) - w =
              MvPolynomial.C c⁻¹ * q * f i₀ + (-(MvPolynomial.C c⁻¹ * q * r) - w) := by
            rw [hsplit]; ring
          rw [hsub_eq]
          exact I.add_mem hmem1 hwI
      have hp_sum : p = ∑ s ∈ p.support, p.coeff s • MvPolynomial.monomial s (1 : K) := by
        conv_lhs => rw [p.as_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hterm : ∀ s ∈ p.support,
          ∃ w ∈ W, p.coeff s • MvPolynomial.monomial s (1 : K) - w ∈ I := by
        intro s hs
        have hsdeg : s.sum (fun _ k => k) ≤ N :=
          (MvPolynomial.le_totalDegree hs).trans hpdeg
        rcases hmon s hsdeg with ⟨w, hwW, hwI⟩
        refine ⟨p.coeff s • w, W.smul_mem (p.coeff s) hwW, ?_⟩
        rw [← smul_sub, Algebra.smul_def]
        exact I.mul_mem_left _ hwI
      choose w hwW hwI using hterm
      refine ⟨∑ s ∈ p.support.attach, w s.1 s.2, W.sum_mem fun s _ => hwW s.1 s.2, ?_⟩
      have hdiff_eq : p - ∑ s ∈ p.support.attach, w s.1 s.2 =
          ∑ s ∈ p.support.attach,
            (p.coeff s.1 • MvPolynomial.monomial s.1 (1 : K) - w s.1 s.2) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_attach p.support fun s => p.coeff s • MvPolynomial.monomial s (1 : K)]
        exact hp_sum
      rw [hdiff_eq]
      exact I.sum_mem fun s _ => hwI s.1 s.2
  -- Step 2: Evaluation `ev : MvPolynomial (Fin ℓ) K →ₗ[K] (S → K)` vanishes on `I` and is
  -- surjective on `W` (via Lagrange indicator polynomials).
  let ev : MvPolynomial (Fin ℓ) K →ₗ[K] (S → K) :=
    { toFun := fun p x => MvPolynomial.eval x.1 p
      map_add' := fun p q => by ext x; simp
      map_smul' := fun a p => by ext x; simp }
  have hev_I : ∀ g ∈ I, ev g = 0 := by
    intro g hg
    refine Submodule.span_induction (p := fun g _ => ev g = 0) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩
      ext x
      exact hS x.1 x.2 i
    · simp
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro a b _ hb
      ext x
      change MvPolynomial.eval x.1 (a * b) = 0
      rw [map_mul]
      have hbx : MvPolynomial.eval x.1 b = 0 := congrFun hb x
      rw [hbx, mul_zero]
  have hev_W_surj : Function.Surjective (ev.domRestrict W) := by
    intro target
    -- Construct Lagrange indicator polynomial `L y` for each `y ∈ S`.
    have hLag : ∀ y : S, ∃ Ly : MvPolynomial (Fin ℓ) K,
        MvPolynomial.eval y.1 Ly = 1 ∧ ∀ x : S, x ≠ y → MvPolynomial.eval x.1 Ly = 0 := by
      intro y
      have hcoord : ∀ z ∈ S.erase y.1, ∃ i : Fin ℓ, y.1 i ≠ z i := by
        intro z hz
        have hne : z ≠ y.1 := (Finset.mem_erase.mp hz).1
        by_contra hall
        push Not at hall
        exact hne (funext fun i => (hall i).symm)
      choose idx hidx using hcoord
      let Ly : MvPolynomial (Fin ℓ) K :=
        ∏ z ∈ (S.erase y.1).attach,
          MvPolynomial.C (y.1 (idx z.1 z.2) - z.1 (idx z.1 z.2))⁻¹ *
            (MvPolynomial.X (idx z.1 z.2) - MvPolynomial.C (z.1 (idx z.1 z.2)))
      refine ⟨Ly, ?_, ?_⟩
      · simp only [Ly, map_prod, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
        refine Finset.prod_eq_one fun z _ => ?_
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (hidx z.1 z.2))
      · intro x hxy
        have hxmem : x.1 ∈ S.erase y.1 :=
          Finset.mem_erase.mpr ⟨fun h => hxy (Subtype.ext h), x.2⟩
        simp only [Ly, map_prod, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
        refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨x.1, hxmem⟩) ?_
        simp
    choose L hL1 hL0 using hLag
    let p : MvPolynomial (Fin ℓ) K := ∑ y : S, MvPolynomial.C (target y) * L y
    have hevp : ev p = target := by
      ext x
      change MvPolynomial.eval x.1 (∑ y : S, MvPolynomial.C (target y) * L y) = target x
      simp only [map_sum, map_mul, MvPolynomial.eval_C]
      rw [Finset.sum_eq_single x]
      · rw [hL1 x, mul_one]
      · intro y _ hyx; rw [hL0 y x hyx.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x) h
    rcases hred p.totalDegree p le_rfl with ⟨w, hwW, hwI⟩
    refine ⟨⟨w, hwW⟩, ?_⟩
    have hdiff : ev (p - w) = 0 := hev_I _ hwI
    rw [map_sub, sub_eq_zero] at hdiff
    exact hdiff.symm.trans hevp
  -- Step 3: Dimension comparison.
  have hfin : Module.finrank K (S → K) ≤ Module.finrank K W :=
    LinearMap.finrank_le_finrank_of_surjective hev_W_surj
  have hW_le : Module.finrank K W ≤ (Box.image monomOf).card := by
    simpa [W] using finrank_span_le_card (R := K)
      (s := (Box.image monomOf : Set (MvPolynomial (Fin ℓ) K)))
  calc S.card
      = Fintype.card S := (Fintype.card_coe S).symm
    _ = Module.finrank K (S → K) := (Module.finrank_pi K).symm
    _ ≤ Module.finrank K W := hfin
    _ ≤ (Box.image monomOf).card := hW_le
    _ ≤ Box.card := Finset.card_image_le
    _ = ∏ i : Fin ℓ, d i := by simp [Box, Fintype.card_piFinset]

end PerturbedBezout

section StrictSignPatterns

private theorem totalDegree_neg_eq {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree = p.totalDegree := by
  have hsup : (-p).support = p.support := by
    ext m; simp [MvPolynomial.mem_support_iff]
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsup]

private theorem totalDegree_finset_sum_le {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private theorem totalDegree_finset_prod_le {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Exact Fréchet derivative of multivariate real polynomial evaluation. -/
private theorem hasFDerivAt_mvPolynomial_eval {ℓ : ℕ} (p : MvPolynomial (Fin ℓ) ℝ) (z : Fin ℓ → ℝ) :
    HasFDerivAt (fun x : Fin ℓ → ℝ => MvPolynomial.eval x p)
      (∑ i : Fin ℓ, (MvPolynomial.eval z (MvPolynomial.pderiv i p)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ => ℝ) i) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C,
      map_zero, zero_smul, Finset.sum_const_zero]
    exact hasFDerivAt_const a z
  | add p q hp hq =>
    have hsum := hp.add hq
    convert hsum using 1
    · ext x; simp
    · ext v
      simp [Finset.sum_add_distrib, add_smul]
  | mul_X p j hp =>
    have hmul := hp.mul (hasFDerivAt_apply j z)
    convert hmul using 1
    · ext x; simp
    · ext v
      simp only [FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_add,
        ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- Partial differentiation drops `totalDegree` by at least `1`. -/
private theorem totalDegree_pderiv_le {ℓ : ℕ} (i : Fin ℓ) (p : MvPolynomial (Fin ℓ) ℝ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hcoeff : (MvPolynomial.pderiv i p).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hne : p.coeff (m + Finsupp.single i 1) ≠ 0 :=
    left_ne_zero_of_mul hcoeff
  have hmem : m + Finsupp.single i 1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (m + Finsupp.single i 1).sum (fun _ k => k) ≤ p.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ k => k) = m.sum (fun _ k => k) + 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
    rw [Finset.sum_ite_eq Finset.univ i]
    simp
  omega

/-- Growth bound for a real multivariate polynomial on `{‖z‖ ≥ 1}`. -/
private theorem abs_eval_le_const_mul_norm_pow {ℓ : ℕ} (F : MvPolynomial (Fin ℓ) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin ℓ → ℝ, 1 ≤ ‖z‖ →
      |MvPolynomial.eval z F| ≤ C * ‖z‖ ^ F.totalDegree := by
  refine ⟨∑ s ∈ F.support, |F.coeff s|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z hz => ?_⟩
  conv_lhs => rw [F.as_sum, map_sum]
  calc |∑ s ∈ F.support, MvPolynomial.eval z (MvPolynomial.monomial s (F.coeff s))|
      ≤ ∑ s ∈ F.support, |MvPolynomial.eval z (MvPolynomial.monomial s (F.coeff s))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ F.support, |F.coeff s| * ‖z‖ ^ F.totalDegree := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [MvPolynomial.eval_monomial, abs_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finset.abs_prod]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hprod : ∏ i : Fin ℓ, |z i ^ (s i)| ≤ ∏ i : Fin ℓ, ‖z‖ ^ (s i) := by
          have hstep : ∀ (t : Finset (Fin ℓ)),
              ∏ i ∈ t, |z i ^ (s i)| ≤ ∏ i ∈ t, ‖z‖ ^ (s i) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp
            | insert a t ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have ha_le : |z a ^ (s a)| ≤ ‖z‖ ^ (s a) := by
                rw [abs_pow]
                have hi : |z a| ≤ ‖z‖ := by
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm z a
                exact pow_le_pow_left₀ (abs_nonneg _) hi (s a)
              exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          exact hstep Finset.univ
        have hsum_deg : ∑ i : Fin ℓ, s i ≤ F.totalDegree := by
          have := MvPolynomial.le_totalDegree hs
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
        calc ∏ i : Fin ℓ, |z i ^ s i|
            ≤ ∏ i : Fin ℓ, ‖z‖ ^ s i := hprod
          _ = ‖z‖ ^ (∑ i : Fin ℓ, s i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ ‖z‖ ^ F.totalDegree := pow_le_pow_right₀ hz hsum_deg
    _ = (∑ s ∈ F.support, |F.coeff s|) * ‖z‖ ^ F.totalDegree := (Finset.sum_mul _ _ _).symm

/-- Core sign-pattern bound on the positive locus `{F > 0}`: if `Even D`, `2 ≤ D`,
`F.totalDegree < D`, and every `σ ∈ T` is realized at a point where `F > 0` and all `P j ≠ 0`
(with `F = ±∏ P j`), then `T.card ≤ (D - 1) ^ ℓ`. -/
private theorem card_signPatterns_pos_le {m ℓ : ℕ}
    (P : Fin m → MvPolynomial (Fin ℓ) ℝ) (F : MvPolynomial (Fin ℓ) ℝ)
    (hF_nz : ∀ z : Fin ℓ → ℝ,
      0 < MvPolynomial.eval z F → ∀ j : Fin m, MvPolynomial.eval z (P j) ≠ 0)
    {D : ℕ} (hDeven : Even D) (hD2 : 2 ≤ D) (hFdeg : F.totalDegree < D)
    (T : Finset (Fin m → Bool))
    (hT : ∀ σ ∈ T, ∃ x : Fin ℓ → ℝ,
      0 < MvPolynomial.eval x F ∧
      ∀ j : Fin m, if σ j then 0 < MvPolynomial.eval x (P j) else MvPolynomial.eval x (P j) < 0) :
    T.card ≤ (D - 1) ^ ℓ := by
  classical
  by_cases hTempty : T = ∅
  · simp [hTempty]
  have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTempty
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hcard1 : T.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun σ₁ h₁ σ₂ h₂ => ?_
      rcases hT σ₁ h₁ with ⟨x₁, _, hs₁⟩
      rcases hT σ₂ h₂ with ⟨x₂, _, hs₂⟩
      have hx : x₁ = x₂ := Subsingleton.elim x₁ x₂
      subst hx
      funext j
      have h1 := hs₁ j
      have h2 := hs₂ j
      cases hσ₁ : σ₁ j <;> cases hσ₂ : σ₂ j <;> simp [hσ₁, hσ₂] at h1 h2 ⊢ <;> linarith
    simpa using hcard1
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓpos⟩⟩
  have hTuniv_ne : (Finset.univ : Finset T).Nonempty := by
    rcases hTne with ⟨σ, hσ⟩; exact ⟨⟨σ, hσ⟩, Finset.mem_univ _⟩
  choose x hxF hxP using fun σ : T => hT σ.1 σ.2
  -- Choose perturbation `δ > 0` small enough to preserve `h (x σ) < -μ / 2`.
  let μ : ℝ := Finset.univ.inf' hTuniv_ne fun σ : T => MvPolynomial.eval (x σ) F
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff hTuniv_ne).mpr fun σ _ => hxF σ
  have hμ_le : ∀ σ : T, μ ≤ MvPolynomial.eval (x σ) F := fun σ =>
    Finset.inf'_le _ (Finset.mem_univ σ)
  let Smax : ℝ := Finset.univ.sup' hTuniv_ne fun σ : T => ∑ i : Fin ℓ, (x σ i) ^ D
  have hSmax_nn : 0 ≤ Smax := by
    rcases hTuniv_ne with ⟨σ₀, hσ₀⟩
    refine le_trans ?_ (Finset.le_sup' (fun σ : T => ∑ i : Fin ℓ, (x σ i) ^ D) hσ₀)
    exact Finset.sum_nonneg fun i _ => hDeven.pow_nonneg _
  let δ : ℝ := μ / (4 * (Smax + 1))
  have hδ_pos : 0 < δ := by positivity
  let h : (Fin ℓ → ℝ) → ℝ := fun z =>
    -MvPolynomial.eval z F + δ * ∑ i : Fin ℓ, (z i) ^ D
  have hh_lt : ∀ σ : T, h (x σ) < -μ / 2 := by
    intro σ
    have hle1 : ∑ i : Fin ℓ, (x σ i) ^ D ≤ Smax :=
      Finset.le_sup' (fun σ : T => ∑ i : Fin ℓ, (x σ i) ^ D) (Finset.mem_univ σ)
    have hle2 : δ * ∑ i : Fin ℓ, (x σ i) ^ D ≤ μ / 4 := by
      calc δ * ∑ i : Fin ℓ, (x σ i) ^ D
          ≤ δ * (Smax + 1) := by nlinarith
        _ = μ / 4 := by simp only [δ]; field_simp
    have hle3 : μ ≤ MvPolynomial.eval (x σ) F := hμ_le σ
    simp only [h]
    linarith
  -- Coercivity: `∃ R ≥ 1`, `‖z‖ > R → 0 ≤ h z`.
  rcases abs_eval_le_const_mul_norm_pow F with ⟨C, hCnn, hCbound⟩
  let R : ℝ := max 1 (C / δ + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hcoercive : ∀ z : Fin ℓ → ℝ, R < ‖z‖ → 0 ≤ h z := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := hR1.trans hz.le
    have hnorm_le : ‖z‖ ^ D ≤ ∑ i : Fin ℓ, (z i) ^ D := by
      have hne_fin : (Finset.univ : Finset (Fin ℓ)).Nonempty := Finset.univ_nonempty
      have hsup : ∃ i₀ : Fin ℓ, ‖z‖ = ‖z i₀‖ := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne_fin (fun i : Fin ℓ => ‖z i‖₊)
        refine ⟨i₀, ?_⟩
        rw [Pi.norm_def, ← Finset.sup'_eq_sup hne_fin, hi₀]
        rfl
      rcases hsup with ⟨i₀, hi₀⟩
      calc ‖z‖ ^ D = |z i₀| ^ D := by rw [hi₀, Real.norm_eq_abs]
        _ = (z i₀) ^ D := by
            rcases hDeven with ⟨k, rfl⟩
            rw [← two_mul, pow_mul, pow_mul, sq_abs]
        _ ≤ ∑ i : Fin ℓ, (z i) ^ D :=
            Finset.single_le_sum (fun i _ => hDeven.pow_nonneg (z i)) (Finset.mem_univ i₀)
    have hF_le : MvPolynomial.eval z F ≤ C * ‖z‖ ^ (D - 1) := by
      calc MvPolynomial.eval z F ≤ |MvPolynomial.eval z F| := le_abs_self _
        _ ≤ C * ‖z‖ ^ F.totalDegree := hCbound z hz1
        _ ≤ C * ‖z‖ ^ (D - 1) := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by omega)) hCnn
    have hpow : ‖z‖ ^ D = ‖z‖ ^ (D - 1) * ‖z‖ := by
      have : D = (D - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hδz : C ≤ δ * ‖z‖ := by
      have hR2 : C / δ + 1 ≤ R := le_max_right _ _
      have : C / δ < ‖z‖ := by linarith
      have := (div_lt_iff₀ hδ_pos).mp this
      linarith
    simp only [h]
    have hnn_pow : 0 ≤ ‖z‖ ^ (D - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hnorm_le hδ_pos.le,
      mul_le_mul_of_nonneg_left hδz hnn_pow]
  -- Continuity and Fréchet derivative of `h`.
  have hh_fderiv : ∀ z : Fin ℓ → ℝ,
      HasFDerivAt h
        (∑ i : Fin ℓ,
          (-MvPolynomial.eval z (MvPolynomial.pderiv i F) + δ * (D : ℝ) * (z i) ^ (D - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ => ℝ) i) z := by
    intro z
    have h1 := (hasFDerivAt_mvPolynomial_eval F z).neg
    have h2 : HasFDerivAt (fun w : Fin ℓ → ℝ => δ * ∑ i : Fin ℓ, (w i) ^ D)
        (∑ i : Fin ℓ, (δ * (D : ℝ) * (z i) ^ (D - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ => ℝ) i) z := by
      have hsum : HasFDerivAt (fun w : Fin ℓ → ℝ => ∑ i : Fin ℓ, (w i) ^ D)
          (∑ i : Fin ℓ, ((D : ℝ) * (z i) ^ (D - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ => ℝ) i) z := by
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)),
            HasFDerivAt (fun w : Fin ℓ → ℝ => (w i) ^ D)
              (((D : ℝ) * (z i) ^ (D - 1)) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ => ℝ) i) z := by
          intro i _
          have hp := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin ℓ => ℝ) i z).pow D
          convert hp using 1
          ext v
          simp [nsmul_eq_mul, mul_assoc]
        exact HasFDerivAt.fun_sum hterm
      convert hsum.const_mul δ using 1
      ext v
      simp [Finset.mul_sum, mul_assoc]
    convert h1.add h2 using 1
    ext v
    simp [Finset.sum_add_distrib, add_smul]
  have hh_cont : Continuous h :=
    Differentiable.continuous (fun z => (hh_fderiv z).differentiableAt)
  let U : Set (Fin ℓ → ℝ) := {z | h z < -μ / 2}
  have hU_open : IsOpen U := isOpen_lt hh_cont continuous_const
  have hU_sub_ball : U ⊆ Metric.closedBall 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have := hcoercive z hgt
    simp only [U, Set.mem_ofPred_eq] at hz
    linarith
  have hU_Fpos : ∀ z ∈ U, 0 < MvPolynomial.eval z F := by
    intro z hz
    simp only [U, Set.mem_ofPred_eq, h] at hz
    have hnn : 0 ≤ δ * ∑ i : Fin ℓ, (z i) ^ D :=
      mul_nonneg hδ_pos.le (Finset.sum_nonneg fun i _ => hDeven.pow_nonneg _)
    linarith
  -- For each `σ : T`, find a critical point `z_σ ∈ connectedComponentIn U (x σ)`.
  have hcrit : ∀ σ : T, ∃ z : Fin ℓ → ℝ,
      z ∈ connectedComponentIn U (x σ) ∧
      ∀ i : Fin ℓ,
        -MvPolynomial.eval z (MvPolynomial.pderiv i F) + δ * (D : ℝ) * (z i) ^ (D - 1) = 0 := by
    intro σ
    let Cσ : Set (Fin ℓ → ℝ) := connectedComponentIn U (x σ)
    have hxU : x σ ∈ U := hh_lt σ
    have hxC : x σ ∈ Cσ := mem_connectedComponentIn hxU
    have hC_sub_U : Cσ ⊆ U := connectedComponentIn_subset U (x σ)
    have hcl_sub : closure Cσ ⊆ Metric.closedBall 0 R :=
      closure_minimal (hC_sub_U.trans hU_sub_ball) Metric.isClosed_closedBall
    have hcl_compact : IsCompact (closure Cσ) :=
      (isCompact_closedBall (0 : Fin ℓ → ℝ) R).of_isClosed_subset isClosed_closure hcl_sub
    have hcl_ne : (closure Cσ).Nonempty := ⟨x σ, subset_closure hxC⟩
    obtain ⟨z, hz_cl, hz_min⟩ := hcl_compact.exists_isMinOn hcl_ne hh_cont.continuousOn
    have hzU : z ∈ U := by
      have hle : h z ≤ h (x σ) := hz_min (subset_closure hxC)
      exact lt_of_le_of_lt hle (hh_lt σ)
    have hCz_open : IsOpen (connectedComponentIn U z) := hU_open.connectedComponentIn
    have hCz_mem : z ∈ connectedComponentIn U z := mem_connectedComponentIn hzU
    obtain ⟨y, hyCz, hyC⟩ := mem_closure_iff.mp hz_cl (connectedComponentIn U z) hCz_open hCz_mem
    have hCeq : connectedComponentIn U z = Cσ := by
      have h1 : connectedComponentIn U z = connectedComponentIn U y :=
        connectedComponentIn_eq hyCz
      have h2 : connectedComponentIn U (x σ) = connectedComponentIn U y :=
        connectedComponentIn_eq hyC
      exact h1.trans h2.symm
    have hzC : z ∈ Cσ := hCeq ▸ hCz_mem
    have hC_open : IsOpen Cσ := hU_open.connectedComponentIn
    have hloc : IsLocalMin h z := by
      refine Filter.eventually_of_mem (hC_open.mem_nhds hzC) fun w hw => ?_
      exact hz_min (subset_closure hw)
    have hf0 : fderiv ℝ h z = 0 := hloc.fderiv_eq_zero
    have hf_eq := (hh_fderiv z).fderiv
    rw [hf0] at hf_eq
    refine ⟨z, hzC, fun i => ?_⟩
    have happ := congrArg (fun L : (Fin ℓ → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) hf_eq.symm
    simp only [FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.proj_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at happ
    rw [Finset.sum_eq_single i] at happ
    · simpa [Pi.single_eq_same] using happ
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  choose z hzC hzEq using hcrit
  -- `z` is injective because `P j` cannot change sign on `connectedComponentIn U (x σ)`.
  have hz_sign : ∀ (σ : T) (j : Fin m),
      if σ.1 j then 0 < MvPolynomial.eval (z σ) (P j) else MvPolynomial.eval (z σ) (P j) < 0 := by
    intro σ j
    have hconn : IsPreconnected (connectedComponentIn U (x σ)) :=
      isPreconnected_connectedComponentIn
    have hPj_cont : Continuous (fun w : Fin ℓ → ℝ => MvPolynomial.eval w (P j)) :=
      Differentiable.continuous (fun w => (hasFDerivAt_mvPolynomial_eval (P j) w).differentiableAt)
    have hPj_nz : ∀ w ∈ connectedComponentIn U (x σ), MvPolynomial.eval w (P j) ≠ 0 :=
      fun w hw => hF_nz w (hU_Fpos w (connectedComponentIn_subset U (x σ) hw)) j
    have hxC : x σ ∈ connectedComponentIn U (x σ) := mem_connectedComponentIn (hh_lt σ)
    have h1 := hxP σ j
    cases hσj : σ.1 j
    · simp only [hσj, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_contra hge
      push Not at hge
      have h0 : (0 : ℝ) ∈ Set.Icc (MvPolynomial.eval (x σ) (P j)) (MvPolynomial.eval (z σ) (P j)) :=
        ⟨h1.le, hge⟩
      obtain ⟨w, hwC, hw0⟩ := hconn.intermediate_value hxC (hzC σ) hPj_cont.continuousOn h0
      exact hPj_nz w hwC hw0
    · simp only [hσj, ↓reduceIte] at h1 ⊢
      by_contra hle
      push Not at hle
      have h0 : (0 : ℝ) ∈ Set.Icc (MvPolynomial.eval (z σ) (P j)) (MvPolynomial.eval (x σ) (P j)) :=
        ⟨hle, h1.le⟩
      obtain ⟨w, hwC, hw0⟩ := hconn.intermediate_value (hzC σ) hxC hPj_cont.continuousOn h0
      exact hPj_nz w hwC hw0
  have hz_inj : Function.Injective z := by
    intro σ₁ σ₂ hEq
    refine Subtype.ext (funext fun j => ?_)
    have h1 := hz_sign σ₁ j
    have h2 := hz_sign σ₂ j
    rw [hEq] at h1
    cases hσ₁ : σ₁.1 j <;> cases hσ₂ : σ₂.1 j <;> simp [hσ₁, hσ₂] at h1 h2 ⊢ <;> linarith
  -- Apply Perturbed Affine Bézout to the system `f i = C (δ * D) * X_i^(D-1) - pderiv i F`.
  let f : Fin ℓ → MvPolynomial (Fin ℓ) ℝ := fun i =>
    MvPolynomial.C (δ * (D : ℝ)) * (MvPolynomial.X i) ^ (D - 1) + (-MvPolynomial.pderiv i F)
  have hf : ∀ i : Fin ℓ, ∃ (c : ℝ) (r : MvPolynomial (Fin ℓ) ℝ),
      c ≠ 0 ∧ r.totalDegree < D - 1 ∧
      f i = MvPolynomial.C c * (MvPolynomial.X i) ^ (D - 1) + r := by
    intro i
    refine ⟨δ * (D : ℝ), -MvPolynomial.pderiv i F, by positivity, ?_, rfl⟩
    rw [totalDegree_neg_eq]
    have h1 := totalDegree_pderiv_le i F
    by_cases hF0 : F.totalDegree = 0
    · have hp0 : MvPolynomial.pderiv i F = 0 := by
        ext m
        rw [MvPolynomial.coeff_pderiv]
        by_cases hmem : m + Finsupp.single i 1 ∈ F.support
        · have hle := MvPolynomial.le_totalDegree hmem
          have hsum : (m + Finsupp.single i 1).sum (fun _ k => k) = m.sum (fun _ k => k) + 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
            simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
            rw [Finset.sum_ite_eq Finset.univ i]
            simp
          omega
        · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
          simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [hp0, MvPolynomial.totalDegree_zero]
      omega
    · omega
  let Z : Finset (Fin ℓ → ℝ) := Finset.univ.image z
  have hZ : ∀ w ∈ Z, ∀ i : Fin ℓ, MvPolynomial.eval w (f i) = 0 := by
    intro w hw i
    rcases Finset.mem_image.mp hw with ⟨σ, _, rfl⟩
    simp only [f, map_add, map_mul, map_pow, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X]
    linarith [hzEq σ i]
  have hBez := card_commonZeros_le_prod_deg (fun _ => D - 1) f hf Z hZ
  have hZcard : Z.card = T.card := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_coe]
  rw [hZcard] at hBez
  simpa using hBez

/-- **Strict Sign-Pattern Bound (unconditional)**: Any `m` real polynomials of total degree at most
`k` in `ℓ` variables realize at most `2 * (2 * (m * k / 2) + 1) ^ ℓ` strict sign patterns. -/
theorem card_strictSignPatterns_le {m ℓ k : ℕ}
    (P : Fin m → MvPolynomial (Fin ℓ) ℝ) (hdeg : ∀ j : Fin m, (P j).totalDegree ≤ k) :
    (@Finset.filter (Fin m → Bool)
      (fun σ => ∃ x : Fin ℓ → ℝ, ∀ j : Fin m,
        if σ j then 0 < MvPolynomial.eval x (P j) else MvPolynomial.eval x (P j) < 0)
      (Classical.decPred _) Finset.univ).card ≤
      2 * (2 * (m * k / 2) + 1) ^ ℓ := by
  classical
  let D : ℕ := 2 * (m * k / 2) + 2
  have hDeven : Even D := ⟨m * k / 2 + 1, by omega⟩
  have hD2 : 2 ≤ D := by omega
  have hDsub : D - 1 = 2 * (m * k / 2) + 1 := by omega
  let F : MvPolynomial (Fin ℓ) ℝ := ∏ j : Fin m, P j
  have hFdeg : F.totalDegree < D := by
    calc F.totalDegree ≤ ∑ j : Fin m, (P j).totalDegree := totalDegree_finset_prod_le _ _
      _ ≤ ∑ _j : Fin m, k := Finset.sum_le_sum fun j _ => hdeg j
      _ = m * k := by simp
      _ < D := by omega
  let Sall : Finset (Fin m → Bool) := Finset.univ.filter fun σ =>
    ∃ x : Fin ℓ → ℝ, ∀ j : Fin m,
      if σ j then 0 < MvPolynomial.eval x (P j) else MvPolynomial.eval x (P j) < 0
  let Spos : Finset (Fin m → Bool) := Finset.univ.filter fun σ =>
    ∃ x : Fin ℓ → ℝ, 0 < MvPolynomial.eval x F ∧
      ∀ j : Fin m, if σ j then 0 < MvPolynomial.eval x (P j) else MvPolynomial.eval x (P j) < 0
  let Sneg : Finset (Fin m → Bool) := Finset.univ.filter fun σ =>
    ∃ x : Fin ℓ → ℝ, 0 < MvPolynomial.eval x (-F) ∧
      ∀ j : Fin m, if σ j then 0 < MvPolynomial.eval x (P j) else MvPolynomial.eval x (P j) < 0
  have hsub : Sall ⊆ Spos ∪ Sneg := by
    intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨x, hx⟩
    have hFne : MvPolynomial.eval x F ≠ 0 := by
      simp only [F, map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      have hj := hx j
      cases hσj : σ j <;> simp [hσj] at hj <;> linarith
    rcases lt_or_gt_of_ne hFne with hlt | hgt
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ?_, hx⟩)
      simp [hlt]
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hgt, hx⟩)
  have hpos_le : Spos.card ≤ (D - 1) ^ ℓ := by
    refine card_signPatterns_pos_le P F (fun z hz j => ?_) hDeven hD2 hFdeg Spos
      (fun σ hσ => (Finset.mem_filter.mp hσ).2)
    intro h0
    have hF0 : MvPolynomial.eval z F = 0 := by
      simp only [F, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
    linarith
  have hneg_le : Sneg.card ≤ (D - 1) ^ ℓ := by
    refine card_signPatterns_pos_le P (-F) (fun z hz j => ?_) hDeven hD2
      (by simpa [totalDegree_neg_eq] using hFdeg) Sneg
      (fun σ hσ => (Finset.mem_filter.mp hσ).2)
    intro h0
    have hF0 : MvPolynomial.eval z (-F) = 0 := by
      simp only [F, map_neg, map_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, neg_zero]
    linarith
  have hcard_eq : (Finset.univ.filter fun σ : Fin m → Bool =>
      ∃ x : Fin ℓ → ℝ, ∀ j : Fin m,
        if σ j then 0 < MvPolynomial.eval x (P j) else MvPolynomial.eval x (P j) < 0).card =
      Sall.card := by
    congr 1
  rw [hcard_eq]
  calc Sall.card ≤ (Spos ∪ Sneg).card := Finset.card_le_card hsub
    _ ≤ Spos.card + Sneg.card := Finset.card_union_le _ _
    _ ≤ (D - 1) ^ ℓ + (D - 1) ^ ℓ := Nat.add_le_add hpos_le hneg_le
    _ = 2 * (2 * (m * k / 2) + 1) ^ ℓ := by rw [hDsub]; ring

end StrictSignPatterns

section BlockyCounting

/-- Convert a Boolean `N × N` matrix to its `{0, 1}` real matrix. -/
@[expose] def boolToZeroOneMatrix {N : ℕ} (B : Fin N → Fin N → Bool) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if B i j then 1 else 0

/-- Convert a Boolean `N × N` matrix to its `{-1, +1}` sign matrix. -/
@[expose] def boolToSignMatrix {N : ℕ} (M : Fin N → Fin N → Bool) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if M i j then 1 else -1

/-- The finite set of Boolean patterns corresponding to blocky `N × N` real matrices. -/
private noncomputable def blockyBoolFinset (N : ℕ) : Finset (Fin N → Fin N → Bool) :=
  @Finset.filter (Fin N → Fin N → Bool)
    (fun B => IsBlocky (boolToZeroOneMatrix B)) (Classical.decPred _) Finset.univ

/-- Every blocky `N × N` Boolean matrix admits a representation with `k ≤ N` nonempty pairwise
disjoint blocks, and hence surjective row/column labelings into `Option (Fin k)`. -/
private theorem exists_tight_blocky_labels {N : ℕ} {B : Fin N → Fin N → Bool}
    (hB : IsBlocky (boolToZeroOneMatrix B)) :
    ∃ (k : ℕ) (_ : k ≤ N) (r c : Fin N → Option (Fin k)),
      (∀ a : Fin k, ∃ i : Fin N, r i = some a) ∧
      (∀ a : Fin k, ∃ j : Fin N, c j = some a) ∧
      ∀ i j : Fin N, B i j = decide (∃ a : Fin k, r i = some a ∧ c j = some a) := by
  classical
  rcases hB with ⟨k₀, S, T, hS, hT, hBeq⟩
  -- Restrict to blocks `a : Fin k₀` where both `S a` and `T a` are nonempty.
  let good : Finset (Fin k₀) := Finset.univ.filter fun a => (S a).Nonempty ∧ (T a).Nonempty
  let k : ℕ := good.card
  let e : good ≃ Fin k := Fintype.equivFin good |>.trans (finCongr (Fintype.card_coe good))
  have hk_le : k ≤ N := by
    -- Pick one row `i_a ∈ S a` per `a ∈ good`; they are distinct since `S` is pairwise disjoint.
    have hex : ∀ a : good, ∃ i : Fin N, i ∈ S a.1 := fun a => (Finset.mem_filter.mp a.2).2.1
    choose pick hpick using hex
    have hinj : Function.Injective pick := by
      intro a b hab
      by_contra hne
      have hne1 : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      exact Set.disjoint_left.mp (hS hne1) (hpick a) (hab ▸ hpick b)
    have hcard := Fintype.card_le_of_injective pick hinj
    simpa [k] using hcard
  let r : Fin N → Option (Fin k) := fun i =>
    if h : ∃ a : good, i ∈ S a.1 then some (e h.choose) else none
  let c : Fin N → Option (Fin k) := fun j =>
    if h : ∃ a : good, j ∈ T a.1 then some (e h.choose) else none
  have hr_eq : ∀ (i : Fin N) (a : good), i ∈ S a.1 → r i = some (e a) := by
    intro i a hi
    have hex : ∃ b : good, i ∈ S b.1 := ⟨a, hi⟩
    have hch : hex.choose = a := by
      by_contra hne
      have hne1 : hex.choose.1 ≠ a.1 := fun h => hne (Subtype.ext h)
      exact Set.disjoint_left.mp (hS hne1) hex.choose_spec hi
    simp only [r, hex, ↓reduceDIte, hch]
  have hc_eq : ∀ (j : Fin N) (a : good), j ∈ T a.1 → c j = some (e a) := by
    intro j a hj
    have hex : ∃ b : good, j ∈ T b.1 := ⟨a, hj⟩
    have hch : hex.choose = a := by
      by_contra hne
      have hne1 : hex.choose.1 ≠ a.1 := fun h => hne (Subtype.ext h)
      exact Set.disjoint_left.mp (hT hne1) hex.choose_spec hj
    simp only [c, hex, ↓reduceDIte, hch]
  refine ⟨k, hk_le, r, c, ?_, ?_, ?_⟩
  · intro a
    rcases (Finset.mem_filter.mp (e.symm a).2).2.1 with ⟨i, hi⟩
    exact ⟨i, by rw [hr_eq i (e.symm a) hi, Equiv.apply_symm_apply]⟩
  · intro a
    rcases (Finset.mem_filter.mp (e.symm a).2).2.2 with ⟨j, hj⟩
    exact ⟨j, by rw [hc_eq j (e.symm a) hj, Equiv.apply_symm_apply]⟩
  · intro i j
    have hiff : (∃ a : Fin k, r i = some a ∧ c j = some a) ↔ (∃ l : Fin k₀, i ∈ S l ∧ j ∈ T l) := by
      constructor
      · rintro ⟨a, hr, hc⟩
        have h1 : ∃ b : good, i ∈ S b.1 := by
          by_contra hnex
          simp only [r, hnex, ↓reduceDIte] at hr
          simp at hr
        have h2 : ∃ b : good, j ∈ T b.1 := by
          by_contra hnex
          simp only [c, hnex, ↓reduceDIte] at hc
          simp at hc
        simp only [r, h1, ↓reduceDIte, Option.some.injEq] at hr
        simp only [c, h2, ↓reduceDIte, Option.some.injEq] at hc
        have heq : h1.choose = h2.choose := e.injective (hr.trans hc.symm)
        exact ⟨h1.choose.1, h1.choose_spec, heq ▸ h2.choose_spec⟩
      · rintro ⟨l, hi, hj⟩
        have hlgood : l ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨i, hi⟩, ⟨j, hj⟩⟩
        exact ⟨e ⟨l, hlgood⟩, hr_eq i ⟨l, hlgood⟩ hi, hc_eq j ⟨l, hlgood⟩ hj⟩
    have hval := hBeq i j
    simp only [boolToZeroOneMatrix, Matrix.of_apply] at hval
    by_cases hex : ∃ a : Fin k, r i = some a ∧ c j = some a
    · have hex₀ : ∃ l : Fin k₀, i ∈ S l ∧ j ∈ T l := hiff.mp hex
      simp only [hex, decide_true]
      simp only [hex₀, ↓reduceIte] at hval
      cases hB : B i j
      · simp [hB] at hval
      · rfl
    · have hnex₀ : ¬ ∃ l : Fin k₀, i ∈ S l ∧ j ∈ T l := fun h => hex (hiff.mpr h)
      simp only [hex, decide_false]
      simp only [hnex₀, ↓reduceIte] at hval
      cases hB : B i j
      · rfl
      · simp [hB] at hval

/-- Upper bound on the number of blocky `N × N` matrices (for `N ≥ 1`):
`#{blocky N × N} ≤ (N / e)^(2 N) * exp(2 + e^2)`. -/
private theorem card_blockyBoolFinset_le_exp {N : ℕ} (hN : 1 ≤ N) :
    ((blockyBoolFinset N).card : ℝ) ≤
      ((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp (2 + Real.exp 2) := by
  classical
  -- Partition `blockyBoolFinset N` by the number `k ≤ N` of nonempty blocks.
  let layer : ℕ → Finset (Fin N → Fin N → Bool) := fun k =>
    Finset.univ.filter fun B =>
      ∃ (r c : Fin N → Option (Fin k)),
        (∀ a : Fin k, ∃ i : Fin N, r i = some a) ∧
        (∀ a : Fin k, ∃ j : Fin N, c j = some a) ∧
        ∀ i j : Fin N, B i j = decide (∃ a : Fin k, r i = some a ∧ c j = some a)
  have hcover : blockyBoolFinset N ⊆ (Finset.range (N + 1)).biUnion layer := by
    intro B hB
    have hBl : IsBlocky (boolToZeroOneMatrix B) := (Finset.mem_filter.mp hB).2
    rcases exists_tight_blocky_labels hBl with ⟨k, hk, r, c, hr, hc, hBeq⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, c, hr, hc, hBeq⟩⟩
  -- For each `k`, `k! * (layer k).card ≤ (k + 1)^(2 N)` via free `Equiv.Perm (Fin k)` action.
  have hlayer : ∀ k : ℕ, k.factorial * (layer k).card ≤ (k + 1) ^ (2 * N) := by
    intro k
    choose r c hr hc hBeq using fun B : layer k => (Finset.mem_filter.mp B.2).2
    let φ : layer k × Equiv.Perm (Fin k) →
        (Fin N → Option (Fin k)) × (Fin N → Option (Fin k)) :=
      fun ⟨B, π⟩ => (fun i => Option.map π (r B i), fun j => Option.map π (c B j))
    have hφ_inj : Function.Injective φ := by
      intro ⟨B₁, π₁⟩ ⟨B₂, π₂⟩ hEq
      have hrEq : ∀ i, Option.map π₁ (r B₁ i) = Option.map π₂ (r B₂ i) :=
        fun i => congrFun (congrArg Prod.fst hEq) i
      have hcEq : ∀ j, Option.map π₁ (c B₁ j) = Option.map π₂ (c B₂ j) :=
        fun j => congrFun (congrArg Prod.snd hEq) j
      have hB_eq : B₁ = B₂ := by
        refine Subtype.ext (funext fun i => funext fun j => ?_)
        rw [hBeq B₁ i j, hBeq B₂ i j]
        congr 1
        refine propext ⟨?_, ?_⟩
        · rintro ⟨a, hra, hca⟩
          have h1 := hrEq i; rw [hra, Option.map_some] at h1
          have h2 := hcEq j; rw [hca, Option.map_some] at h2
          refine ⟨π₂.symm (π₁ a), ?_, ?_⟩
          · cases hr2 : r B₂ i with
            | none => simp [hr2] at h1
            | some b =>
              simp only [hr2, Option.map_some, Option.some.injEq] at h1
              rw [h1, Equiv.symm_apply_apply]
          · cases hc2 : c B₂ j with
            | none => simp [hc2] at h2
            | some b =>
              simp only [hc2, Option.map_some, Option.some.injEq] at h2
              rw [h2, Equiv.symm_apply_apply]
        · rintro ⟨a, hra, hca⟩
          have h1 := hrEq i; rw [hra, Option.map_some] at h1
          have h2 := hcEq j; rw [hca, Option.map_some] at h2
          refine ⟨π₁.symm (π₂ a), ?_, ?_⟩
          · cases hr1 : r B₁ i with
            | none => simp [hr1] at h1
            | some b =>
              simp only [hr1, Option.map_some, Option.some.injEq] at h1
              rw [← h1, Equiv.symm_apply_apply]
          · cases hc1 : c B₁ j with
            | none => simp [hc1] at h2
            | some b =>
              simp only [hc1, Option.map_some, Option.some.injEq] at h2
              rw [← h2, Equiv.symm_apply_apply]
      subst hB_eq
      have hπ_eq : π₁ = π₂ := by
        refine Equiv.ext fun a => ?_
        rcases hr B₁ a with ⟨i, hi⟩
        have h1 := hrEq i
        simp only [hi, Option.map_some, Option.some.injEq] at h1
        exact h1
      subst hπ_eq
      rfl
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_pi, Fintype.card_option, Finset.prod_const, Finset.card_univ] at hcard
    have hpow : (k + 1) ^ N * (k + 1) ^ N = (k + 1) ^ (2 * N) := by
      rw [← pow_add, two_mul]
    linarith
  have hsum_nat : (blockyBoolFinset N).card ≤ ∑ k ∈ Finset.range (N + 1), (layer k).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsum_real : ((blockyBoolFinset N).card : ℝ) ≤
      ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) ^ (2 * N)) / (k.factorial : ℝ) := by
    have h1 : ((blockyBoolFinset N).card : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1), ((layer k).card : ℝ) := by exact_mod_cast hsum_nat
    refine h1.trans (Finset.sum_le_sum fun k _ => ?_)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [le_div_iff₀ hfac_pos]
    have hnat : ((layer k).card : ℝ) * (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (2 * N) := by
      have := hlayer k
      have h' : (layer k).card * k.factorial ≤ (k + 1) ^ (2 * N) := by linarith
      exact_mod_cast h'
    simpa [Nat.cast_add, Nat.cast_one] using hnat
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- For each `k`: `(k + 1)^(2 N) ≤ (N / e)^(2 N) * e^2 * (e^2)^k`.
  have hterm : ∀ k : ℕ,
      ((k + 1 : ℝ) ^ (2 * N)) / (k.factorial : ℝ) ≤
        ((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp 2 *
          ((Real.exp 2) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hexp1 : ((k + 1 : ℝ) / (N : ℝ)) ≤ Real.exp ((k + 1 : ℝ) / (N : ℝ) - 1) := by
      linarith [Real.add_one_le_exp ((k + 1 : ℝ) / (N : ℝ) - 1)]
    have hpow : ((k + 1 : ℝ) / (N : ℝ)) ^ (2 * N) ≤
        Real.exp (((2 * N : ℕ) : ℝ) * ((k + 1 : ℝ) / (N : ℝ) - 1)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hexp1 (2 * N)
    have harg : (((2 * N : ℕ) : ℝ) * ((k + 1 : ℝ) / (N : ℝ) - 1)) =
        2 * (k : ℝ) + 2 - (2 * N : ℕ) := by
      push_cast
      field_simp
    rw [harg] at hpow
    have hpow2 : (k + 1 : ℝ) ^ (2 * N) ≤
        ((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp 2 * (Real.exp 2) ^ k := by
      have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (2 * N))
      have hlhs : ((k + 1 : ℝ) / (N : ℝ)) ^ (2 * N) * (N : ℝ) ^ (2 * N) =
          (k + 1 : ℝ) ^ (2 * N) := by
        rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      rw [hlhs] at hmul
      refine hmul.trans_eq ?_
      rw [div_pow, Real.exp_sub, ← Real.exp_nat_mul, mul_one, Real.exp_add,
        ← Real.exp_nat_mul]
      have h2k : ((k : ℝ) * 2) = 2 * (k : ℝ) := mul_comm _ _
      rw [h2k]
      ring
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_iff₀ hfac_pos]
    calc (k + 1 : ℝ) ^ (2 * N)
        ≤ ((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp 2 * (Real.exp 2) ^ k := hpow2
      _ = ((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp 2 * ((Real.exp 2) ^ k / (k.factorial : ℝ)) *
            (k.factorial : ℝ) := by field_simp
  have hexp_sum : ∑ k ∈ Finset.range (N + 1), (Real.exp 2) ^ k / (k.factorial : ℝ) ≤
      Real.exp (Real.exp 2) :=
    Real.sum_le_exp_of_nonneg (Real.exp_pos 2).le (N + 1)
  calc ((blockyBoolFinset N).card : ℝ)
      ≤ ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) ^ (2 * N)) / (k.factorial : ℝ) := hsum_real
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          ((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp 2 *
            ((Real.exp 2) ^ k / (k.factorial : ℝ)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp 2 *
          ∑ k ∈ Finset.range (N + 1), (Real.exp 2) ^ k / (k.factorial : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp 2 * Real.exp (Real.exp 2) := by
        gcongr
    _ = ((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp (2 + Real.exp 2) := by
        rw [Real.exp_add]; ring

end BlockyCounting

section Lemma23AndTheorem24

/-- **Lemma 23**: For all `N ≥ 1` and `r ≤ N / 2`, the number of `N × N` sign matrices with
sign spiky rank at most `r` is at most `N ^ (6 * r * N)`. -/
theorem card_signMatrix_signSpikyRank_le {N r : ℕ} (hN : 1 ≤ N) (hr : r ≤ N / 2) :
    (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
      signSpikyRank (boolToSignMatrix M) ≤ r).card ≤ N ^ (6 * r * N) := by
  classical
  -- Case 1: `r = 0`. No sign matrix has sign spiky rank 0 (since `N ≥ 1` and entries are `±1`).
  by_cases hr0 : r = 0
  · subst hr0
    have hemp : (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        signSpikyRank (boolToSignMatrix M) ≤ 0) = ∅ := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      by_contra hle
      have h0 : signSpikyRank (boolToSignMatrix M) = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
      rcases (signSpikyRank_le_iff (A := boolToSignMatrix M) (r := 0)).mp h0.le with ⟨B, hss, hB0⟩
      have hB_eq : B = 0 := by
        rcases (spikyRank_le_iff (M := B) (r := 0)).mp hB0 with ⟨S, _, hsum⟩
        simpa using hsum
      let i₀ : Fin N := ⟨0, by omega⟩
      have hsign := hss i₀ i₀
      rw [hB_eq, Matrix.zero_apply, sign_zero] at hsign
      simp only [boolToSignMatrix, Matrix.of_apply] at hsign
      cases hM : M i₀ i₀ <;> simp [hM, sign_pos, sign_neg] at hsign
    rw [hemp]
    simp
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hN2 : 2 ≤ N := by omega
  -- Case 2: `2 ≤ N ≤ 29`. Trivially `2^(N²) ≤ N^(6 N) ≤ N^(6 r N)`.
  by_cases hNsmall : N ≤ 29
  · have h2pow : 2 ^ N ≤ N ^ 6 := by
      interval_cases N <;> norm_num
    calc (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
            signSpikyRank (boolToSignMatrix M) ≤ r).card
        ≤ (Finset.univ : Finset (Fin N → Fin N → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ (N * N) := by
          simp [Fintype.card_pi, pow_mul]
      _ = (2 ^ N) ^ N := by rw [pow_mul]
      _ ≤ (N ^ 6) ^ N := Nat.pow_le_pow_left h2pow N
      _ = N ^ (6 * N) := by rw [← pow_mul]
      _ ≤ N ^ (6 * r * N) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          nlinarith
  -- Case 3: `N ≥ 30` and `r ≥ 1`. Combine blocky-matrix count with strict sign-pattern bound!
  have hN30 : 30 ≤ N := by omega
  let eIdx : Fin N × Fin N ≃ Fin (N * N) := finProdFinEquiv
  let eVar : (Fin r × Fin N ⊕ Fin r × Fin N) ≃ Fin (2 * r * N) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
      ((finSumFinEquiv).trans (finCongr (by ring)))
  -- For a fixed tuple of `r` blocky Boolean matrices `B : Fin r → Fin N → Fin N → Bool`,
  -- define the `N²` degree-`≤ 2` polynomials in `2 r N` variables.
  let polyOf : (Fin r → Fin N → Fin N → Bool) → Fin (N * N) → MvPolynomial (Fin (2 * r * N)) ℝ :=
    fun B q =>
      let p := eIdx.symm q
      ∑ l : Fin r,
        MvPolynomial.C (if B l p.1 p.2 then (1 : ℝ) else 0) *
          (MvPolynomial.X (eVar (Sum.inl (l, p.1))) * MvPolynomial.X (eVar (Sum.inr (l, p.2))))
  have hdeg : ∀ B q, (polyOf B q).totalDegree ≤ 2 := by
    intro B q
    refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun l _ => ?_)
    calc (MvPolynomial.C (if B l (eIdx.symm q).1 (eIdx.symm q).2 then (1 : ℝ) else 0) *
            (MvPolynomial.X (eVar (Sum.inl (l, (eIdx.symm q).1))) *
              MvPolynomial.X (eVar (Sum.inr (l, (eIdx.symm q).2))))).totalDegree
        ≤ (MvPolynomial.C _).totalDegree +
            (MvPolynomial.X (eVar (Sum.inl (l, (eIdx.symm q).1))) *
              MvPolynomial.X (eVar (Sum.inr (l, (eIdx.symm q).2)))).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + ((MvPolynomial.X _).totalDegree + (MvPolynomial.X _).totalDegree) := by
          simp only [MvPolynomial.totalDegree_C, zero_add]
          exact MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 := by
          simp [MvPolynomial.totalDegree_X]
  let realize : (Fin r → Fin N → Fin N → Bool) → Finset (Fin N → Fin N → Bool) := fun B =>
    Finset.univ.filter fun M =>
      ∃ x : Fin (2 * r * N) → ℝ, ∀ q : Fin (N * N),
        if M (eIdx.symm q).1 (eIdx.symm q).2
        then 0 < MvPolynomial.eval x (polyOf B q)
        else MvPolynomial.eval x (polyOf B q) < 0
  let blockyTuples : Finset (Fin r → Fin N → Fin N → Bool) :=
    Fintype.piFinset fun _ : Fin r => blockyBoolFinset N
  -- Every `M` with `signSpikyRank (boolToSignMatrix M) ≤ r` lies in `realize B` for some `B`.
  have hcover :
      (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        signSpikyRank (boolToSignMatrix M) ≤ r) ⊆
      blockyTuples.biUnion realize := by
    intro M hM
    have hspr : signSpikyRank (boolToSignMatrix M) ≤ r := (Finset.mem_filter.mp hM).2
    rcases (signSpikyRank_le_iff (A := boolToSignMatrix M) (r := r)).mp hspr with ⟨A, hss, hArk⟩
    rcases (spikyRank_le_iff (M := A) (r := r)).mp hArk with ⟨S, hS, hAsum⟩
    choose Br u v hBr hSeq using hS
    let Bbool : Fin r → Fin N → Fin N → Bool := fun l i j => decide (Br l i j = 1)
    have hBbool_eq : ∀ l, boolToZeroOneMatrix (Bbool l) = Br l := by
      intro l
      ext i j
      simp only [boolToZeroOneMatrix, Matrix.of_apply, Bbool]
      rcases hBr l with ⟨k, R, C, _, _, hBeq⟩
      have hv := hBeq i j
      by_cases hex : ∃ a, i ∈ R a ∧ j ∈ C a
      · simp only [hex, ↓reduceIte] at hv
        simp [hv]
      · simp only [hex, ↓reduceIte] at hv
        simp [hv]
    have hBmem : Bbool ∈ blockyTuples := by
      simp only [blockyTuples, Fintype.mem_piFinset]
      intro l
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hBbool_eq l]
      exact hBr l
    refine Finset.mem_biUnion.mpr ⟨Bbool, hBmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    let x : Fin (2 * r * N) → ℝ := fun idx =>
      match eVar.symm idx with
      | Sum.inl (l, i) => u l i
      | Sum.inr (l, j) => v l j
    refine ⟨x, fun q => ?_⟩
    set p := eIdx.symm q
    have heval : MvPolynomial.eval x (polyOf Bbool q) = A p.1 p.2 := by
      rw [hAsum, Matrix.sum_apply]
      simp only [polyOf, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, p]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hSeq l, Matrix.hadamard_apply, Matrix.vecMulVec_apply, ← hBbool_eq l]
      simp only [boolToZeroOneMatrix, Matrix.of_apply, x, Equiv.symm_apply_apply]
    rw [heval]
    have hsign := hss p.1 p.2
    simp only [boolToSignMatrix, Matrix.of_apply] at hsign
    cases hMp : M p.1 p.2
    · simp only [hMp, Bool.false_eq_true, ↓reduceIte] at hsign ⊢
      have hneg : SignType.sign (A p.1 p.2) = -1 := by
        rw [← hsign, sign_neg (by norm_num : (-1 : ℝ) < 0)]
      exact sign_eq_neg_one_iff.mp hneg
    · simp only [hMp, ↓reduceIte] at hsign ⊢
      have hpos : SignType.sign (A p.1 p.2) = 1 := by
        rw [← hsign, sign_pos (by norm_num : (0 : ℝ) < 1)]
      exact sign_eq_one_iff.mp hpos
  -- Bound `(realize B).card ≤ 2 * (2 * N^2 + 1) ^ (2 * r * N)` using `card_strictSignPatterns_le`.
  have hrealize_le : ∀ B : Fin r → Fin N → Fin N → Bool,
      (realize B).card ≤ 2 * (2 * (N * N) + 1) ^ (2 * r * N) := by
    intro B
    let ψ : (Fin N → Fin N → Bool) ≃ (Fin (N * N) → Bool) :=
      { toFun := fun M q => M (eIdx.symm q).1 (eIdx.symm q).2
        invFun := fun σ i j => σ (eIdx (i, j))
        left_inv := fun M => by ext i j; simp
        right_inv := fun σ => by ext q; simp }
    have hcard_eq : (realize B).card =
        (Finset.univ.filter fun σ : Fin (N * N) → Bool =>
          ∃ x : Fin (2 * r * N) → ℝ, ∀ q : Fin (N * N),
            if σ q then 0 < MvPolynomial.eval x (polyOf B q)
            else MvPolynomial.eval x (polyOf B q) < 0).card := by
      refine Finset.card_bij (fun M _ => ψ M) (fun M hM => ?_)
        (fun M₁ _ M₂ _ h => ψ.injective h) (fun σ hσ => ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩
      · refine ⟨ψ.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ψ.apply_symm_apply σ⟩
        have h' := (Finset.mem_filter.mp hσ).2
        simpa [ψ] using h'
    rw [hcard_eq]
    have hsp := card_strictSignPatterns_le (polyOf B) (hdeg B)
    have hsimp : 2 * (N * N * 2 / 2) + 1 = 2 * (N * N) + 1 := by omega
    rwa [hsimp] at hsp
  -- Combine all bounds in `ℝ`.
  have hcount_nat :
      (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        signSpikyRank (boolToSignMatrix M) ≤ r).card ≤
      (blockyBoolFinset N).card ^ r * (2 * (2 * (N * N) + 1) ^ (2 * r * N)) := by
    calc (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
            signSpikyRank (boolToSignMatrix M) ≤ r).card
        ≤ (blockyTuples.biUnion realize).card := Finset.card_le_card hcover
      _ ≤ ∑ B ∈ blockyTuples, (realize B).card := Finset.card_biUnion_le
      _ ≤ ∑ _B ∈ blockyTuples, (2 * (2 * (N * N) + 1) ^ (2 * r * N)) :=
          Finset.sum_le_sum fun B _ => hrealize_le B
      _ = blockyTuples.card * (2 * (2 * (N * N) + 1) ^ (2 * r * N)) := by simp
      _ = (blockyBoolFinset N).card ^ r * (2 * (2 * (N * N) + 1) ^ (2 * r * N)) := by
          simp [blockyTuples, Fintype.card_piFinset]
  suffices hreal :
      ((blockyBoolFinset N).card : ℝ) ^ r *
        (2 * (2 * (N : ℝ) ^ 2 + 1) ^ (2 * r * N)) ≤ (N : ℝ) ^ (6 * r * N) by
    have h1 : ((Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        signSpikyRank (boolToSignMatrix M) ≤ r).card : ℝ) ≤ (N : ℝ) ^ (6 * r * N) := by
      have hcast : ((Finset.univ.filter fun M : Fin N → Fin N → Bool =>
          signSpikyRank (boolToSignMatrix M) ≤ r).card : ℝ) ≤
          ((blockyBoolFinset N).card : ℝ) ^ r *
            (2 * (2 * (N : ℝ) ^ 2 + 1) ^ (2 * r * N)) := by
        have h' : (2 * (N * N) + 1 : ℝ) = 2 * (N : ℝ) ^ 2 + 1 := by ring
        rw [← h']
        exact_mod_cast hcount_nat
      exact hcast.trans hreal
    exact_mod_cast h1
  -- Show the base inequality for `N ≥ 30`:
  -- `2 * ((N / e)^(2 N) * exp(2 + e^2)) * (2 N^2 + 1)^(2 N) ≤ N^(6 N)`.
  have hNreal : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN30
  have he_lo : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hbase :
      2 * (((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp (2 + Real.exp 2)) *
        (2 * (N : ℝ) ^ 2 + 1) ^ (2 * N) ≤ (N : ℝ) ^ (6 * N) := by
    have hexp2_lt : Real.exp (2 + Real.exp 2) ≤ (3 : ℝ) ^ 10 := by
      have h2e : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have harg : 2 + Real.exp 2 ≤ 10 := by
        rw [h2e]; nlinarith
      calc Real.exp (2 + Real.exp 2) ≤ Real.exp 10 := Real.exp_le_exp.mpr harg
        _ = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 10
    have hratio : (2 * (N : ℝ) ^ 2 + 1) / ((N : ℝ) ^ 2 * Real.exp 1) ≤ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hpow60 :
        ((2 * (N : ℝ) ^ 2 + 1) / ((N : ℝ) ^ 2 * Real.exp 1)) ^ (2 * N) ≤ (3 / 4 : ℝ) ^ 60 := by
      calc ((2 * (N : ℝ) ^ 2 + 1) / ((N : ℝ) ^ 2 * Real.exp 1)) ^ (2 * N)
          ≤ (3 / 4 : ℝ) ^ (2 * N) := pow_le_pow_left₀ (by positivity) hratio (2 * N)
        _ ≤ (3 / 4 : ℝ) ^ 60 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hnum : (2 : ℝ) * (3 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ 60 ≤ 1 := by norm_num
    have hprod_le :
        2 * Real.exp (2 + Real.exp 2) *
          ((2 * (N : ℝ) ^ 2 + 1) / ((N : ℝ) ^ 2 * Real.exp 1)) ^ (2 * N) ≤ 1 := by
      calc 2 * Real.exp (2 + Real.exp 2) *
            ((2 * (N : ℝ) ^ 2 + 1) / ((N : ℝ) ^ 2 * Real.exp 1)) ^ (2 * N)
          ≤ 2 * (3 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ 60 := by gcongr
        _ ≤ 1 := hnum
    have hN6_pos : (0 : ℝ) < (N : ℝ) ^ (6 * N) := by positivity
    have hident :
        2 * (((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp (2 + Real.exp 2)) *
          (2 * (N : ℝ) ^ 2 + 1) ^ (2 * N) =
        (2 * Real.exp (2 + Real.exp 2) *
          ((2 * (N : ℝ) ^ 2 + 1) / ((N : ℝ) ^ 2 * Real.exp 1)) ^ (2 * N)) *
          (N : ℝ) ^ (6 * N) := by
      rw [div_pow, div_pow, mul_pow, ← pow_mul]
      have h6 : (N : ℝ) ^ (6 * N) = (N : ℝ) ^ (2 * N) * (N : ℝ) ^ (2 * (2 * N)) := by
        rw [← pow_add]; congr 1; omega
      rw [h6]
      field_simp
    rw [hident]
    nlinarith
  -- Raise the base bound to the `r`-th power (`r ≥ 1`, using `2 ≤ 2^r`).
  have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr1
    simpa using this
  have hbl := card_blockyBoolFinset_le_exp hN
  calc ((blockyBoolFinset N).card : ℝ) ^ r * (2 * (2 * (N : ℝ) ^ 2 + 1) ^ (2 * r * N))
      ≤ (((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp (2 + Real.exp 2)) ^ r *
          ((2 : ℝ) ^ r * ((2 * (N : ℝ) ^ 2 + 1) ^ (2 * N)) ^ r) := by
        have hpow_eq : (2 * (N : ℝ) ^ 2 + 1) ^ (2 * r * N) =
            ((2 * (N : ℝ) ^ 2 + 1) ^ (2 * N)) ^ r := by
          rw [← pow_mul]; congr 1; ring
        rw [hpow_eq]
        gcongr
    _ = (2 * (((N : ℝ) / Real.exp 1) ^ (2 * N) * Real.exp (2 + Real.exp 2)) *
          (2 * (N : ℝ) ^ 2 + 1) ^ (2 * N)) ^ r := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ ((N : ℝ) ^ (6 * N)) ^ r := pow_le_pow_left₀ (by positivity) hbase r
    _ = (N : ℝ) ^ (6 * r * N) := by rw [← pow_mul]; congr 1; ring

/-- **Theorem 24 / Theorem 6 (counting form)**: For all `N ≥ 2`, the number of `N × N` sign
matrices with `signSpikyRank < N / (12 log₂ N)` is at most `2^(N² / 2)`. -/
theorem card_signMatrix_signSpikyRank_lt_le {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.univ.filter fun M : Fin N → Fin N → Bool =>
      (signSpikyRank (boolToSignMatrix M) : ℝ) < (N : ℝ) / (12 * Real.logb 2 N)).card : ℝ) ≤
      (2 : ℝ) ^ ((N : ℝ) ^ 2 / 2) := by
  classical
  set r : ℕ := Nat.floor ((N : ℝ) / (12 * Real.logb 2 N))
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 N := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hN)
  have hlog_pos : (0 : ℝ) < Real.logb 2 N := by linarith
  have hr_le_real : (r : ℝ) ≤ (N : ℝ) / (12 * Real.logb 2 N) :=
    Nat.floor_le (by positivity)
  have hr_le_half : r ≤ N / 2 := by
    have h1 : (r : ℝ) ≤ (N : ℝ) / 12 := by
      refine hr_le_real.trans ?_
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num) (by linarith)
    have h2 : 2 * r ≤ N := by
      have : (2 * r : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hsub :
      (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        (signSpikyRank (boolToSignMatrix M) : ℝ) < (N : ℝ) / (12 * Real.logb 2 N)) ⊆
      (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        signSpikyRank (boolToSignMatrix M) ≤ r) := by
    intro M hM
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Nat.le_floor (le_of_lt (Finset.mem_filter.mp hM).2)
  have hcard_le :
      (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        (signSpikyRank (boolToSignMatrix M) : ℝ) < (N : ℝ) / (12 * Real.logb 2 N)).card ≤
      N ^ (6 * r * N) :=
    (Finset.card_le_card hsub).trans (card_signMatrix_signSpikyRank_le (by omega) hr_le_half)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hexp_le : (6 * r * N : ℝ) * Real.logb 2 N ≤ (N : ℝ) ^ 2 / 2 := by
    have hmul : (r : ℝ) * (12 * Real.logb 2 N) ≤ (N : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hr_le_real
    nlinarith
  have hpow_eq : ((N : ℝ) ^ (6 * r * N)) = (2 : ℝ) ^ ((6 * r * N : ℝ) * Real.logb 2 N) := by
    rw [← Real.rpow_natCast (N : ℝ) (6 * r * N)]
    have hN2 : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 N) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
    conv_lhs => rw [hN2]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring_nf
  calc ((Finset.univ.filter fun M : Fin N → Fin N → Bool =>
          (signSpikyRank (boolToSignMatrix M) : ℝ) < (N : ℝ) / (12 * Real.logb 2 N)).card : ℝ)
      ≤ ((N ^ (6 * r * N) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = (N : ℝ) ^ (6 * r * N) := by push_cast; rfl
    _ = (2 : ℝ) ^ ((6 * r * N : ℝ) * Real.logb 2 N) := hpow_eq
    _ ≤ (2 : ℝ) ^ ((N : ℝ) ^ 2 / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

/-- **Theorem 24 / Theorem 6 (probability form)**: For all `N ≥ 2`, the fraction of `N × N`
sign matrices with `spr_±(M) ≥ N / (12 log₂ N)` (and hence also `spr(M) ≥ N / (12 log₂ N)`) is
at least `1 - 2 ^ (-N² / 2)`. -/
theorem prob_signMatrix_signSpikyRank_ge {N : ℕ} (hN : 2 ≤ N) :
    1 - (2 : ℝ) ^ (-((N : ℝ) ^ 2 / 2)) ≤
      ((Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        (N : ℝ) / (12 * Real.logb 2 N) ≤ (signSpikyRank (boolToSignMatrix M) : ℝ)).card : ℝ) /
        ((Fintype.card (Fin N → Fin N → Bool) : ℕ) : ℝ) := by
  classical
  set good := Finset.univ.filter fun M : Fin N → Fin N → Bool =>
    (N : ℝ) / (12 * Real.logb 2 N) ≤ (signSpikyRank (boolToSignMatrix M) : ℝ)
  set bad := Finset.univ.filter fun M : Fin N → Fin N → Bool =>
    (signSpikyRank (boolToSignMatrix M) : ℝ) < (N : ℝ) / (12 * Real.logb 2 N)
  have hpart : good.card + bad.card = Fintype.card (Fin N → Fin N → Bool) := by
    have hdisj : Disjoint good bad := by
      refine Finset.disjoint_left.mpr fun M h1 h2 => ?_
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      linarith
    have hunion : good ∪ bad = Finset.univ := by
      ext M
      simp only [Finset.mem_union, good, bad, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have htot : ((Fintype.card (Fin N → Fin N → Bool) : ℕ) : ℝ) = (2 : ℝ) ^ ((N : ℝ) ^ 2) := by
    have hnat : Fintype.card (Fin N → Fin N → Bool) = 2 ^ (N * N) := by
      simp [Fintype.card_pi, pow_mul]
    rw [hnat, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have htot_pos : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) ^ 2) := by positivity
  have hbad := card_signMatrix_signSpikyRank_lt_le hN
  have hpart_r : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ ((N : ℝ) ^ 2) := by
    rw [← htot]; exact_mod_cast hpart
  have hdiv : (bad.card : ℝ) / (2 : ℝ) ^ ((N : ℝ) ^ 2) ≤ (2 : ℝ) ^ (-((N : ℝ) ^ 2 / 2)) := by
    calc (bad.card : ℝ) / (2 : ℝ) ^ ((N : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ ((N : ℝ) ^ 2 / 2) / (2 : ℝ) ^ ((N : ℝ) ^ 2) := by gcongr
      _ = (2 : ℝ) ^ ((N : ℝ) ^ 2 / 2 - (N : ℝ) ^ 2) :=
          (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ (-((N : ℝ) ^ 2 / 2)) := by congr 1; ring
  rw [htot]
  have hgood_div : (good.card : ℝ) / (2 : ℝ) ^ ((N : ℝ) ^ 2) =
      1 - (bad.card : ℝ) / (2 : ℝ) ^ ((N : ℝ) ^ 2) := by
    field_simp
    linarith
  linarith

/-- **Existence corollary of Theorem 24**: For every `N ≥ 2`, there exists an `N × N` sign matrix
with `spr_±(M) ≥ N / (12 log₂ N)`. -/
theorem exists_signMatrix_signSpikyRank_ge {N : ℕ} (hN : 2 ≤ N) :
    ∃ M : Fin N → Fin N → Bool,
      (N : ℝ) / (12 * Real.logb 2 N) ≤ (signSpikyRank (boolToSignMatrix M) : ℝ) := by
  classical
  have hprob := prob_signMatrix_signSpikyRank_ge hN
  have hneg : -((N : ℝ) ^ 2 / 2) < 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hlt1 : (2 : ℝ) ^ (-((N : ℝ) ^ 2 / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
  have hpos_div : (0 : ℝ) <
      ((Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        (N : ℝ) / (12 * Real.logb 2 N) ≤ (signSpikyRank (boolToSignMatrix M) : ℝ)).card : ℝ) /
        ((Fintype.card (Fin N → Fin N → Bool) : ℕ) : ℝ) := by linarith
  have htot_pos : (0 : ℝ) < ((Fintype.card (Fin N → Fin N → Bool) : ℕ) : ℝ) := by positivity
  have hcard_pos : 0 < (Finset.univ.filter fun M : Fin N → Fin N → Bool =>
      (N : ℝ) / (12 * Real.logb 2 N) ≤ (signSpikyRank (boolToSignMatrix M) : ℝ)).card := by
    have : (0 : ℝ) < ((Finset.univ.filter fun M : Fin N → Fin N → Bool =>
        (N : ℝ) / (12 * Real.logb 2 N) ≤ (signSpikyRank (boolToSignMatrix M) : ℝ)).card : ℝ) :=
      (div_pos_iff_of_pos_right htot_pos).mp hpos_div
    exact_mod_cast this
  obtain ⟨M, hM⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨M, (Finset.mem_filter.mp hM).2⟩

end Lemma23AndTheorem24

section Proposition42

/-- **VC-dimension lower bound for sign spiky rank (Section 7)**: If a real matrix `M` shatters
a set of `k ≥ 2` rows (meaning every `±1` pattern on those `k` rows appears as a column of `M`),
then `spr_±(M) ≥ k / (12 log₂ k)`. -/
theorem signSpikyRank_ge_of_shatters {m n : Type*} [Finite m] [Finite n] {k : ℕ} (hk : 2 ≤ k)
    (M : Matrix m n ℝ) (row : Fin k → m)
    (hshat : ∀ v : Fin k → Bool, ∃ col : n,
      ∀ i : Fin k, SignType.sign (M (row i) col) = if v i then 1 else -1) :
    (k : ℝ) / (12 * Real.logb 2 k) ≤ (signSpikyRank M : ℝ) := by
  rcases exists_signMatrix_signSpikyRank_ge hk with ⟨S, hS⟩
  choose col hcol using fun j : Fin k => hshat (fun i => S i j)
  have hsame : SameSign (boolToSignMatrix S) (M.submatrix row col) := by
    intro i j
    simp only [boolToSignMatrix, Matrix.of_apply, Matrix.submatrix_apply, hcol j i]
    cases S i j
    · simp [sign_neg (by norm_num : (-1 : ℝ) < 0)]
    · simp [sign_pos (by norm_num : (0 : ℝ) < 1)]
  have hle1 : signSpikyRank (boolToSignMatrix S) ≤ signSpikyRank (M.submatrix row col) := by
    refine le_csInf ?_ ?_
    · exact ⟨spikyRank (M.submatrix row col), M.submatrix row col, fun _ _ => rfl, le_rfl⟩
    · rintro r ⟨B, hBss, hBrk⟩
      exact Nat.sInf_le ⟨B, fun i j => (hsame i j).trans (hBss i j), hBrk⟩
  have hle2 : signSpikyRank (M.submatrix row col) ≤ signSpikyRank M :=
    signSpikyRank_submatrix_le M row col
  have hle : (signSpikyRank (boolToSignMatrix S) : ℝ) ≤ (signSpikyRank M : ℝ) := by
    exact_mod_cast (hle1.trans hle2)
  exact hS.trans hle

/-- The `2ⁿ × 2ⁿ` Inner Product sign matrix `IP_n(x, y) = (-1)^⟨x, y⟩`. -/
@[expose] def innerProductSignMatrix (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun x y =>
    (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n => x i = true ∧ y i = true).card

/-- The `2ⁿ × 2ⁿ` Disjointness sign matrix `DISJ_n(x, y) = +1` if `x ∩ y = ∅` and `-1` otherwise. -/
@[expose] def disjointnessSignMatrix (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun x y => if ∀ i : Fin n, ¬ (x i = true ∧ y i = true) then 1 else -1

/-- **Proposition 42 (Inner Product)**: For all `n ≥ 2`, `spr_±(IP_n) ≥ n / (12 log₂ n)`. -/
theorem signSpikyRank_innerProduct_ge {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / (12 * Real.logb 2 n) ≤ (signSpikyRank (innerProductSignMatrix n) : ℝ) := by
  let row : Fin n → (Fin n → Bool) := fun i j => decide (j = i)
  refine signSpikyRank_ge_of_shatters hn (innerProductSignMatrix n) row fun v => ?_
  refine ⟨fun j => !v j, fun i => ?_⟩
  simp only [innerProductSignMatrix, Matrix.of_apply, row]
  cases hv : v i
  · have hfilt : (Finset.univ.filter fun j : Fin n => decide (j = i) = true ∧ (!v j) = true) =
        {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; simp [hv]
    rw [hfilt, Finset.card_singleton, pow_one, sign_neg (by norm_num : (-1 : ℝ) < 0)]
    rfl
  · have hfilt : (Finset.univ.filter fun j : Fin n => decide (j = i) = true ∧ (!v j) = true) =
        ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩
      simp [hv] at h
    rw [hfilt, Finset.card_empty, pow_zero, sign_pos (by norm_num : (0 : ℝ) < 1)]
    rfl

/-- **Proposition 42 (Disjointness)**: For all `n ≥ 2`, `spr_±(DISJ_n) ≥ n / (12 log₂ n)`. -/
theorem signSpikyRank_disjointness_ge {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / (12 * Real.logb 2 n) ≤ (signSpikyRank (disjointnessSignMatrix n) : ℝ) := by
  let row : Fin n → (Fin n → Bool) := fun i j => decide (j = i)
  refine signSpikyRank_ge_of_shatters hn (disjointnessSignMatrix n) row fun v => ?_
  refine ⟨fun j => !v j, fun i => ?_⟩
  cases hv : v i
  · have hval : disjointnessSignMatrix n (row i) (fun j => !v j) = -1 := by
      simp only [disjointnessSignMatrix, Matrix.of_apply, row]
      have hnot : ¬ (∀ j : Fin n, ¬ (decide (j = i) = true ∧ (!v j) = true)) := by
        intro hall
        exact hall i ⟨by simp, by simp [hv]⟩
      simp only [hnot, ↓reduceIte]
    rw [hval, sign_neg (by norm_num : (-1 : ℝ) < 0)]
    rfl
  · have hval : disjointnessSignMatrix n (row i) (fun j => !v j) = 1 := by
      simp only [disjointnessSignMatrix, Matrix.of_apply, row]
      have hyes : ∀ j : Fin n, ¬ (decide (j = i) = true ∧ (!v j) = true) := by
        rintro j ⟨hj, h2⟩
        have hjeq : j = i := of_decide_eq_true hj
        subst hjeq
        simp [hv] at h2
      split_ifs
      rfl
    rw [hval, sign_pos (by norm_num : (0 : ℝ) < 1)]
    rfl

end Proposition42

end Papers.lipics_icalp_2026_106
