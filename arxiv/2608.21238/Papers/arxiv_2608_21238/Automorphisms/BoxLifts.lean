module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas P. Braun, Oscar Lewis, Matteo
   Sacchi, Sakura Schafer-Nameki, "$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers",
   arXiv:2608.21238 (v1), https://arxiv.org/abs/2608.21238v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21238.PrepotentialAndWeights
public import Papers.arxiv_2608_21238.Automorphisms.DomainWalls

/-!
# Box-Graph Lift Classifications and Kähler Form Equivariance

Formalizes the Section 4.4 box-graph lift classifications and Kähler form equivariance results of
Braun, Lewis, Sacchi, and Schäfer-Nameki, *$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers*
(`arXiv:2608.21238v1`) under standard Lean axioms:

- Non-existence of an $E$-intersection-preserving lift negating $F$
  (`no_lift_interchanging_su2_rows`), and exact classification $\{1, \mu_s\}$ of all $I_{1,9}$
  isometries fixing $E$ and all blowup classes $M_1, \dots, M_8$
  (`isometry_fixing_matterCurve_iff`).
- Genuine-carrier counterexample $\mu_{t,4}\mu_s\mu_{t,4}$ to Section 4.4 Item 3
  (`item3Counterexample`) and sharp classification $\{1, \mu_{t,4}\mu_s\mu_{t,4}\}$ of all
  $I_{1,9}$ isometries fixing $E$ and $F - M_1, \dots, F - M_8$
  (`isometry_fixing_rulingFiber_sub_matterCurve_iff`).
- Kähler form equivariance (`curveVolume (kahlerClass ...)` pullback formulas) under the
  S-duality domain wall $\mu_s$ and the mixed-gluing involutions $\mu_{t,n}$.

## Main declarations

- `Papers.arxiv_2608_21238.no_lift_interchanging_su2_rows`,
  `Papers.arxiv_2608_21238.isometry_fixing_matterCurve_iff`
- `Papers.arxiv_2608_21238.item3Counterexample`,
  `Papers.arxiv_2608_21238.item3Counterexample_fixes_E_and_F_sub_M_ne_one`,
  `Papers.arxiv_2608_21238.isometry_fixing_rulingFiber_sub_matterCurve_iff`
- `Papers.arxiv_2608_21238.curveVolume_kahlerClass_domainWall_eq_muS`,
  `Papers.arxiv_2608_21238.curveVolume_kahlerClass_mixedGluing_eq_muTN`

## Source correspondence

- `G2-SCFT.tex` Section 4.4 Items 1–4
- `G2-SCFT.tex` `\label{eq:DWtransf}`, `\label{eq:DWtransn}` (Sections 2 and 4.4)

## Formalization notes

- Section 4.4 Item 3 claims that fixing $E$ and all $F - M_i$ uniquely forces the identity
  isometry; `item3Counterexample` ($\mu_{t,4}\mu_s\mu_{t,4}$) is a non-identity $I_{1,9}$ isometry
  satisfying all stated conditions (`item3Counterexample_fixes_E_and_F_sub_M_ne_one`), and
  `isometry_fixing_rulingFiber_sub_matterCurve_iff` proves that $\{1, \mu_{t,4}\mu_s\mu_{t,4}\}$
  are the exact two lifts.
-/

public section

namespace Papers.arxiv_2608_21238

open scoped BigOperators
open TauCeti

attribute [local simp]
  dp9Isom_one_carrierEquiv dp9Isom_mul_carrierEquiv dp9Isom_inv_carrierEquiv

/-! ### 1. Box-Graph Lift Classification -/

/-- Any linear map sending $F \mapsto -F$ (interchanging top and bottom $\mathfrak{su}(2)$-doublet
rows $M_i \leftrightarrow M_i - F$) negates $F \cdot E$ from $+2$ to $-2$, so cannot preserve
intersection with $E$. -/
theorem no_lift_interchanging_su2_rows (f : dp9Lattice →ₗ[ℤ] dp9Lattice)
    (hF : f rulingFiber = -rulingFiber) :
    dp9Lattice.integralForm (f rulingFiber) ellipticFiber ≠
      dp9Lattice.integralForm rulingFiber ellipticFiber := by
  rw [hF, map_neg, LinearMap.neg_apply, integralForm_rulingFiber_ellipticFiber]
  omega

/-- Any isometry of $I_{1,9}$ fixing $E$ and all eight blowup curves $M_i$ is either $1$ or
$\mu_s$. -/
theorem isometry_fixing_matterCurve_iff (f : IntegralLattice.Isometry dp9Lattice dp9Lattice) :
    (f.carrierEquiv ellipticFiber = ellipticFiber ∧
      ∀ i : Fin 8, f.carrierEquiv (matterCurve i) = matterCurve i) ↔
    f = 1 ∨ f = muS := by
  constructor
  · rintro ⟨hE, hM⟩
    set F' := f.carrierEquiv rulingFiber
    set S' := f.carrierEquiv rulingSection
    have hFM : ∀ i : Fin 8, dp9Coord F' (Fin.natAdd 2 i) = 0 := by
      intro i
      have hi : dp9Lattice.integralForm F' (matterCurve i) = 0 := by
        rw [← hM i, f.carrierEquiv_map_integralForm, integralForm_rulingFiber_matterCurve]
      rw [dp9Lattice_integralForm_apply] at hi
      fin_cases i <;> (simp [Fin.sum_univ_eight] at hi ⊢; omega)
    have hSM : ∀ i : Fin 8, dp9Coord S' (Fin.natAdd 2 i) = 0 := by
      intro i
      have hi : dp9Lattice.integralForm S' (matterCurve i) = 0 := by
        rw [← hM i, f.carrierEquiv_map_integralForm, integralForm_rulingSection_matterCurve]
      rw [dp9Lattice_integralForm_apply] at hi
      fin_cases i <;> (simp [Fin.sum_univ_eight] at hi ⊢; omega)
    have hFF : 2 * dp9Coord F' 0 * dp9Coord F' 1 = 0 := by
      have h0 : dp9Lattice.integralForm F' F' = 0 := by
        rw [f.carrierEquiv_map_integralForm, integralForm_rulingFiber_self]
      rw [dp9Lattice_integralForm_apply] at h0
      simp only [hFM, mul_zero, Finset.sum_const_zero, sub_zero] at h0
      linarith
    have hFE : dp9Coord F' 0 + dp9Coord F' 1 = 1 := by
      have h2 : dp9Lattice.integralForm F' ellipticFiber = 2 := by
        rw [← hE, f.carrierEquiv_map_integralForm, integralForm_rulingFiber_ellipticFiber]
      rw [dp9Lattice_integralForm_apply] at h2
      simp only [dp9Coord_ellipticFiber, hFM, zero_mul, Finset.sum_const_zero, sub_zero] at h2
      norm_num at h2
      linarith
    have hSE : dp9Coord S' 0 + dp9Coord S' 1 = 1 := by
      have h2 : dp9Lattice.integralForm S' ellipticFiber = 2 := by
        rw [← hE, f.carrierEquiv_map_integralForm, integralForm_rulingSection_ellipticFiber]
      rw [dp9Lattice_integralForm_apply] at h2
      simp only [dp9Coord_ellipticFiber, hSM, zero_mul, Finset.sum_const_zero, sub_zero] at h2
      norm_num at h2
      linarith
    have hFS : dp9Coord F' 0 * dp9Coord S' 1 + dp9Coord F' 1 * dp9Coord S' 0 = 1 := by
      have h1 : dp9Lattice.integralForm F' S' = 1 := by
        rw [f.carrierEquiv_map_integralForm, integralForm_rulingFiber_rulingSection]
      rw [dp9Lattice_integralForm_apply] at h1
      simp only [hFM, zero_mul, Finset.sum_const_zero, sub_zero] at h1
      exact h1
    have hF_cases : (dp9Coord F' 0 = 1 ∧ dp9Coord F' 1 = 0) ∨
        (dp9Coord F' 0 = 0 ∧ dp9Coord F' 1 = 1) := by
      rcases mul_eq_zero.mp (by linarith : dp9Coord F' 0 * dp9Coord F' 1 = 0) with h | h
      · exact Or.inr ⟨h, by linarith⟩
      · exact Or.inl ⟨by linarith, h⟩
    rcases hF_cases with ⟨hF0, hF1⟩ | ⟨hF0, hF1⟩
    · left
      have hS1 : dp9Coord S' 1 = 1 := by nlinarith
      have hS0 : dp9Coord S' 0 = 0 := by linarith
      have hFeq : f.carrierEquiv rulingFiber = rulingFiber := by
        change F' = rulingFiber
        rw [eq_ruling_matter_comb F', hF0, hF1]; simp [hFM]
      have hSeq : f.carrierEquiv rulingSection = rulingSection := by
        change S' = rulingSection
        rw [eq_ruling_matter_comb S', hS0, hS1]; simp [hSM]
      apply dp9Isom_ext
      intro x
      rw [dp9Isom_one_carrierEquiv]
      conv_lhs => rw [eq_ruling_matter_comb x]
      simp only [map_add, map_zsmul, map_sum, hFeq, hSeq, hM]
      exact (eq_ruling_matter_comb x).symm
    · right
      have hS0 : dp9Coord S' 0 = 1 := by nlinarith
      have hS1 : dp9Coord S' 1 = 0 := by linarith
      have hFeq : f.carrierEquiv rulingFiber = rulingSection := by
        change F' = rulingSection
        rw [eq_ruling_matter_comb F', hF0, hF1]; simp [hFM]
      have hSeq : f.carrierEquiv rulingSection = rulingFiber := by
        change S' = rulingFiber
        rw [eq_ruling_matter_comb S', hS0, hS1]; simp [hSM]
      apply dp9Isom_ext
      intro x
      conv_lhs => rw [eq_ruling_matter_comb x]
      conv_rhs => rw [eq_ruling_matter_comb x]
      simp only [map_add, map_zsmul, map_sum, hFeq, hSeq, hM,
        muS_carrierEquiv_rulingFiber, muS_carrierEquiv_rulingSection, muS_carrierEquiv_matterCurve]
  · rintro (rfl | rfl)
    · simp
    · exact ⟨muS_carrierEquiv_ellipticFiber, muS_carrierEquiv_matterCurve⟩

/-- Non-identity isometry $\mu_{t,4}\mu_s\mu_{t,4} \in \mathrm{Isometry}(I_{1,9}, I_{1,9})$
preserving all intersection pairings, fixing $E$, and fixing $F - M_i$ for every $i = 1, \dots, 8$,
while sending $F \mapsto \Sigma + 4F - \sum_{j=1}^8 M_j \neq F$. -/
noncomputable def item3Counterexample : IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  muTN 4 * muS * muTN 4

theorem item3Counterexample_fixes_E_and_F_sub_M_ne_one :
    item3Counterexample.carrierEquiv ellipticFiber = ellipticFiber ∧
      (∀ i : Fin 8,
        item3Counterexample.carrierEquiv (rulingFiber - matterCurve i) =
          rulingFiber - matterCurve i) ∧
      item3Counterexample.carrierEquiv rulingFiber ≠ rulingFiber ∧
      item3Counterexample ≠ 1 := by
  have hM4 : ∀ i : Fin 8, (muTN 4).carrierEquiv (matterCurve i) = rulingFiber - matterCurve i := by
    intro i; rw [muTN_eq_muTVec, muTVec_carrierEquiv_matterCurve]
    have hi : (prefixBitVector 4).1 i = 1 := by fin_cases i <;> decide
    simp [hi]
  have hFM4 : ∀ i : Fin 8,
      (muTN 4).carrierEquiv (rulingFiber - matterCurve i) = matterCurve i := by
    intro i; rw [map_sub, muTN_eq_muTVec, muTVec_carrierEquiv_rulingFiber, ← muTN_eq_muTVec, hM4 i]
    abel
  have hF_coord : dp9Coord (item3Counterexample.carrierEquiv rulingFiber) 1 = 1 := by
    simp [item3Counterexample, muTN_eq_muTVec, Fin.sum_univ_eight]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [item3Counterexample, muTN_eq_muTVec]
  · intro i
    rw [item3Counterexample]
    simp only [dp9Isom_mul_carrierEquiv]
    rw [hFM4 i, muS_carrierEquiv_matterCurve, hM4 i]
  · intro hF
    have h0 := hF_coord
    rw [hF, dp9Coord_rulingFiber] at h0
    exact absurd h0 (by decide)
  · intro h1
    have h0 := hF_coord
    rw [h1, dp9Isom_one_carrierEquiv, dp9Coord_rulingFiber] at h0
    exact absurd h0 (by decide)

/-- The isometries of $I_{1,9}$ fixing $E$ and all $F - M_i$ ($i = 1, \dots, 8$) are precisely
$\{1, \mu_{t,4}\mu_s\mu_{t,4}\}$. -/
theorem isometry_fixing_rulingFiber_sub_matterCurve_iff
    (f : IntegralLattice.Isometry dp9Lattice dp9Lattice) :
    (f.carrierEquiv ellipticFiber = ellipticFiber ∧
      ∀ i : Fin 8, f.carrierEquiv (rulingFiber - matterCurve i) = rulingFiber - matterCurve i) ↔
    f = 1 ∨ f = item3Counterexample := by
  have hM4 : ∀ i : Fin 8, (muTN 4).carrierEquiv (matterCurve i) = rulingFiber - matterCurve i := by
    intro i; rw [muTN_eq_muTVec, muTVec_carrierEquiv_matterCurve]
    have hi : (prefixBitVector 4).1 i = 1 := by fin_cases i <;> decide
    simp [hi]
  have hFM4 : ∀ i : Fin 8,
      (muTN 4).carrierEquiv (rulingFiber - matterCurve i) = matterCurve i := by
    intro i; rw [map_sub, muTN_eq_muTVec, muTVec_carrierEquiv_rulingFiber, ← muTN_eq_muTVec, hM4 i]
    abel
  constructor
  · rintro ⟨hE, hFM⟩
    set g := muTN 4 * f * muTN 4
    have hg : g.carrierEquiv ellipticFiber = ellipticFiber ∧
        ∀ i : Fin 8, g.carrierEquiv (matterCurve i) = matterCurve i := by
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [g, dp9Isom_mul_carrierEquiv]
        rw [muTN_eq_muTVec, muTVec_carrierEquiv_ellipticFiber, hE,
          muTVec_carrierEquiv_ellipticFiber]
      · simp only [g, dp9Isom_mul_carrierEquiv]
        rw [hM4 i, hFM i, hFM4 i]
    rcases (isometry_fixing_matterCurve_iff g).mp hg with hg1 | hgs
    · left
      calc
        f = 1 * f * 1 := by simp
        _ = (muTN 4 * muTN 4) * f * (muTN 4 * muTN 4) := by rw [muTN_mul_self]
        _ = muTN 4 * g * muTN 4 := by simp only [g, mul_assoc]
        _ = 1 := by rw [hg1, mul_one, muTN_mul_self]
    · right
      calc
        f = 1 * f * 1 := by simp
        _ = (muTN 4 * muTN 4) * f * (muTN 4 * muTN 4) := by rw [muTN_mul_self]
        _ = muTN 4 * g * muTN 4 := by simp only [g, mul_assoc]
        _ = item3Counterexample := by rw [hgs]; rfl
  · rintro (rfl | rfl)
    · simp
    · exact ⟨item3Counterexample_fixes_E_and_F_sub_M_ne_one.1,
        item3Counterexample_fixes_E_and_F_sub_M_ne_one.2.1⟩

/-! ### 2. Kähler Form Equivariance -/

/-- Kähler form equivariance under S-duality domain wall $\mu_s$: transforming
$(m_\lambda, \phi, m_i) \mapsto (-m_\lambda, \phi + \frac{m_\lambda}{2}, m_i +
\frac{m_\lambda}{2})$ pulls back curve volumes along $\mu_s$. -/
theorem curveVolume_kahlerClass_domainWall_eq_muS (φ mlambda : ℝ) (m : Fin 8 → ℝ)
    (C : dp9Lattice) :
    curveVolume (kahlerClass (φ + mlambda / 2) (-mlambda) (fun i ↦ m i + mlambda / 2)) C =
      curveVolume (kahlerClass φ mlambda m) (muS.carrierEquiv C) := by
  have hC : muS.carrierEquiv C =
      dp9Coord C 0 • rulingSection + dp9Coord C 1 • rulingFiber +
        ∑ i : Fin 8, dp9Coord C (Fin.natAdd 2 i) • matterCurve i := by
    conv_lhs => rw [eq_ruling_matter_comb C]
    simp only [map_add, map_zsmul, map_sum, muS_carrierEquiv_rulingFiber,
      muS_carrierEquiv_rulingSection, muS_carrierEquiv_matterCurve]
  have h0 : dp9Coord (muS.carrierEquiv C) 0 = dp9Coord C 1 := by
    rw [hC]; simp [Fin.sum_univ_eight]
  have h1 : dp9Coord (muS.carrierEquiv C) 1 = dp9Coord C 0 := by
    rw [hC]; simp [Fin.sum_univ_eight]
  have hm : ∀ i : Fin 8,
      dp9Coord (muS.carrierEquiv C) (Fin.natAdd 2 i) = dp9Coord C (Fin.natAdd 2 i) := by
    intro i; rw [hC]; fin_cases i <;> simp [Fin.sum_univ_eight]
  simp only [curveVolume_def, realIntersection_def, kahlerClass_apply, toRealClass_apply,
    h0, h1, hm, Fin.sum_univ_eight]
  norm_num; ring

/-- Kähler form equivariance under mixed gluing $\mu_{t,n}$: for arbitrary Coulomb branch
parameter $\phi \in \mathbb{R}$, negating $m_1, \dots, m_{2n}$ and shifting
$m_\lambda \mapsto m_\lambda + \sum_{i=1}^{2n} m_i$ (eq. (2.20) and §4.4) pulls back curve volumes
along $\mu_{t,n}$. -/
theorem curveVolume_kahlerClass_mixedGluing_eq_muTN (n : Fin 5) (φ mlambda : ℝ) (m : Fin 8 → ℝ)
    (C : dp9Lattice) :
    let m' : Fin 8 → ℝ := fun i ↦ if i.val < 2 * n.val then -m i else m i
    let ml' : ℝ := mlambda + ∑ i ∈ Finset.univ.filter (fun i : Fin 8 ↦ i.val < 2 * n.val), m i
    curveVolume (kahlerClass φ ml' m') C =
      curveVolume (kahlerClass φ mlambda m) ((muTN n).carrierEquiv C) := by
  intro m' ml'
  have hp : ∀ i : Fin 8,
      (bitVal ((prefixBitVector n).1 i) : ℝ) = if i.val < 2 * n.val then 1 else 0 := fun i ↦ by
    have hbv : bitVal ((prefixBitVector n).1 i) = if i.val < 2 * n.val then 1 else 0 := by
      change bitVal (if i.val < 2 * n.val then 1 else 0) = _
      split_ifs <;> simp
    rw [hbv]
    split_ifs <;> norm_num
  have hsum_bv : (∑ i : Fin 8, (bitVal ((prefixBitVector n).1 i) : ℝ)) = 2 * (n.val : ℝ) := by
    have hz : ∑ i : Fin 8, bitVal ((prefixBitVector n).1 i) = 2 * (n.val : ℤ) := by
      rw [← two_mul_bitHalfWeight (prefixBitVector n), bitHalfWeight_prefixBitVector]
    exact_mod_cast hz
  have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have hbit : ∀ i : Fin 8,
      (if (prefixBitVector n).1 i = 1 then rulingFiber - matterCurve i else matterCurve i) =
        bitVal ((prefixBitVector n).1 i) • rulingFiber +
          (1 - 2 * bitVal ((prefixBitVector n).1 i)) • matterCurve i := fun i ↦ by
    rcases hz2 ((prefixBitVector n).1 i) with h | h
    · simp only [h, zero_ne_one, ↓reduceIte, bitVal_zero, zero_smul, mul_zero, sub_zero,
        one_smul, zero_add]
    · simp only [h, ↓reduceIte, bitVal_one, one_smul]; norm_num; abel
  have hC : (muTN n).carrierEquiv C =
      dp9Coord C 0 • rulingFiber +
        dp9Coord C 1 • (rulingSection + (n.val : ℤ) • rulingFiber -
          ∑ i : Fin 8, bitVal ((prefixBitVector n).1 i) • matterCurve i) +
        ∑ i : Fin 8, dp9Coord C (Fin.natAdd 2 i) •
          (bitVal ((prefixBitVector n).1 i) • rulingFiber +
            (1 - 2 * bitVal ((prefixBitVector n).1 i)) • matterCurve i) := by
    conv_lhs => rw [eq_ruling_matter_comb C]
    rw [muTN_eq_muTVec]
    simp only [map_add, map_zsmul, map_sum, muTVec_carrierEquiv_rulingFiber,
      muTVec_carrierEquiv_rulingSection, bitHalfWeight_prefixBitVector,
      muTVec_carrierEquiv_matterCurve, hbit]
  have hn0 : ∀ i : Fin 8, (0 : Fin 10) ≠ Fin.natAdd 2 i := fun i h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hn1 : ∀ i : Fin 8, (1 : Fin 10) ≠ Fin.natAdd 2 i := fun i h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hn2 : ∀ j i : Fin 8, Fin.natAdd 2 j = Fin.natAdd 2 i ↔ j = i := fun j i ↦ by
    simp [Fin.ext_iff]
  have h0 : dp9Coord ((muTN n).carrierEquiv C) 0 =
      dp9Coord C 0 + (n.val : ℤ) * dp9Coord C 1 +
        ∑ i : Fin 8, bitVal ((prefixBitVector n).1 i) * dp9Coord C (Fin.natAdd 2 i) := by
    rw [hC]
    simp only [map_add, map_sub, map_zsmul, map_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, dp9Coord_rulingFiber, dp9Coord_rulingSection,
      dp9Coord_matterCurve, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 10) ≠ 1),
      Pi.single_eq_of_ne (hn0 _), mul_one, mul_zero, sub_zero, zero_add, add_zero,
      Finset.sum_const_zero]
    have hs : (∑ x : Fin 8, dp9Coord C (Fin.natAdd 2 x) * bitVal ((prefixBitVector n).1 x)) =
        ∑ i : Fin 8, bitVal ((prefixBitVector n).1 i) * dp9Coord C (Fin.natAdd 2 i) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hs, mul_comm (dp9Coord C 1) _]
  have h1 : dp9Coord ((muTN n).carrierEquiv C) 1 = dp9Coord C 1 := by
    rw [hC]
    simp only [map_add, map_sub, map_zsmul, map_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, dp9Coord_rulingFiber, dp9Coord_rulingSection,
      dp9Coord_matterCurve, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 10) ≠ 0),
      Pi.single_eq_of_ne (hn1 _), mul_one, mul_zero, sub_zero, zero_add, add_zero,
      Finset.sum_const_zero]
  have hm : ∀ i : Fin 8,
      dp9Coord ((muTN n).carrierEquiv C) (Fin.natAdd 2 i) =
        -bitVal ((prefixBitVector n).1 i) * dp9Coord C 1 +
          (1 - 2 * bitVal ((prefixBitVector n).1 i)) * dp9Coord C (Fin.natAdd 2 i) := by
    intro i
    rw [hC]
    simp only [map_add, map_sub, map_zsmul, map_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, dp9Coord_rulingFiber, dp9Coord_rulingSection,
      dp9Coord_matterCurve, Pi.single_eq_of_ne (hn0 i).symm, Pi.single_eq_of_ne (hn1 i).symm,
      mul_zero, zero_add, add_zero, Pi.single_apply, hn2, mul_ite, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hK0 : ∀ ph ml' m0, kahlerClass ph ml' m0 0 = 2 * ph + ml' := fun ph ml' m0 ↦ by
    simp [kahlerClass_apply]
  have hK1 : ∀ ph ml' m0, kahlerClass ph ml' m0 1 = 2 * ph := fun ph ml' m0 ↦ by
    simp [kahlerClass_apply]
  have hK2 : ∀ ph ml' m0 (i : Fin 8), kahlerClass ph ml' m0 (Fin.natAdd 2 i) = m0 i - ph :=
    fun ph ml' m0 i ↦ by
      rw [kahlerClass_apply]
      have hne0 : (Fin.natAdd 2 i).val ≠ 0 := by simp
      have hne1 : (Fin.natAdd 2 i).val ≠ 1 := by simp; omega
      simp only [hne0, ↓reduceDIte, hne1]
      exact congrArg (· - ph) (congrArg m0 (Fin.ext (by simp)))
  have hm' : ∀ i : Fin 8, m' i = (1 - 2 * (bitVal ((prefixBitVector n).1 i) : ℝ)) * m i := by
    intro i; simp only [m', hp]; split_ifs <;> ring
  have hml' : ml' = mlambda + ∑ i : Fin 8, (bitVal ((prefixBitVector n).1 i) : ℝ) * m i := by
    simp only [ml', Finset.sum_filter, hp]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  simp only [curveVolume_def, realIntersection_def, toRealClass_apply, hK0, hK1, hK2, h0, h1, hm]
  push_cast
  simp only [hm', hml']
  have hsplit1 :
      (∑ i : Fin 8, ((1 - 2 * (bitVal ((prefixBitVector n).1 i) : ℝ)) * m i - φ) *
          (dp9Coord C (Fin.natAdd 2 i) : ℝ)) =
        (∑ i : Fin 8, (m i - φ) * (dp9Coord C (Fin.natAdd 2 i) : ℝ)) -
          2 * ∑ i : Fin 8, (bitVal ((prefixBitVector n).1 i) : ℝ) * m i *
            (dp9Coord C (Fin.natAdd 2 i) : ℝ) := by
    simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsplit2 :
      (∑ i : Fin 8, (m i - φ) *
          (-(bitVal ((prefixBitVector n).1 i) : ℝ) * (dp9Coord C 1 : ℝ) +
            (1 - 2 * (bitVal ((prefixBitVector n).1 i) : ℝ)) *
              (dp9Coord C (Fin.natAdd 2 i) : ℝ))) =
        -(dp9Coord C 1 : ℝ) * ∑ i : Fin 8, (bitVal ((prefixBitVector n).1 i) : ℝ) * m i +
          φ * (dp9Coord C 1 : ℝ) * ∑ i : Fin 8, (bitVal ((prefixBitVector n).1 i) : ℝ) +
          (∑ i : Fin 8, (m i - φ) * (dp9Coord C (Fin.natAdd 2 i) : ℝ)) -
          2 * (∑ i : Fin 8, (bitVal ((prefixBitVector n).1 i) : ℝ) * m i *
            (dp9Coord C (Fin.natAdd 2 i) : ℝ)) +
          2 * φ * ∑ i : Fin 8, (bitVal ((prefixBitVector n).1 i) : ℝ) *
            (dp9Coord C (Fin.natAdd 2 i) : ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit1, hsplit2, hsum_bv]
  ring

end Papers.arxiv_2608_21238
