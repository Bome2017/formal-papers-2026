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

public import Papers.arxiv_2608_21238.Automorphisms.DomainWalls
public import Papers.arxiv_2608_21238.PrepotentialAndWeights

/-!
# Weyl Reflections, Root Sets $R_\pm$ vs. $R_\pm^{\mathrm{aff}}$, and $E_8$ Spanning

Formalizes Sections 4.1 and 5.5 and Appendix C of Braun, Lewis, Sacchi, and Schäfer-Nameki,
*$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`) under standard Lean axioms:

- Root Weyl reflections $w_\alpha$ (`weylReflection`), the identification $w_{\alpha_1} = \mu_s$,
  conjugation $f w_r f^{-1} = w_{f(r)}$, and commutativity $[w_\beta, \mu_{t,4}] = 1$ for
  $(-2)$-roots $\beta \in \Lambda_{D_8}$.
- Strict $E_8$ root sets $R_\pm \subset \Lambda_{E_8}$ ($64$ roots each) vs. affine root sets
  $R_\pm^{\mathrm{aff}} \subset E^\perp$ ($128$ roots each, bijective to $\mathcal{S}$), the
  genuine-carrier counterexample $\Sigma - M_1 - M_2 \in R_+^{\mathrm{aff}} \setminus
  \Lambda_{E_8}$,
  and the $\mathbb{Z}$-span $\langle R_+ \cup R_- \rangle_{\mathbb{Z}} = \Lambda_{E_8}$.

## Main declarations

- `Papers.arxiv_2608_21238.weylReflection`, `weylReflection_e8SimpleRoot_zero_eq_muS`,
  `weylReflection_conj`, `weylReflection_comm_muTN_four`
- `Papers.arxiv_2608_21238.e8RootPlus`, `e8RootMinus`, `affineRootPlus`, `affineRootMinus`
- `Papers.arxiv_2608_21238.affineRootPlusOfVec`, `affineRootPlusEquiv`,
  `affineRootMinusEquiv`, `span_e8RootSet_eq_e8Submodule`

## Source correspondence

- `G2-SCFT.tex` `\label{eq:defdomainwallplus}`,
  `\label{eq: generic alpha in R}` (Section 5.5)
- `G2-SCFT.tex` `\label{eq: generic form of a curve}` (Appendix C)

## Formalization notes

- Section 4.1 Equation (4.11) omits the trailing root factor $\alpha$ in
  $w_\alpha(\Gamma) = \Gamma + (\alpha \cdot \Gamma)\alpha$ (`weylReflection_carrierEquiv_apply`).
- Section 5.5 Eqs. (5.28) & (5.31) (lines 4598/4623) vs. Eq. (5.36) (line 4666) and Appendix C
  lines 5949–5975: restricting to $\Lambda_{E_8}$ forces $n_1 = 0$ ($|R_\pm| = 64$, e.g.
  $\Sigma - M_1 - M_2 \in E^\perp \setminus \Lambda_{E_8}$,
  `sigma_sub_m1_m2_not_mem_e8Submodule`), whereas replacing $\Lambda_{E_8}$ by $E^\perp$ gives
  $|R_\pm^{\mathrm{aff}}| = 128$ bijective to $\mathcal{S}$ while preserving
  $\langle R_+ \cup R_- \rangle_{\mathbb{Z}} = \Lambda_{E_8}$ (`span_e8RootSet_eq_e8Submodule`).
-/

public section

namespace Papers.arxiv_2608_21238

open scoped BigOperators
open TauCeti

attribute [local simp]
  dp9Isom_one_carrierEquiv dp9Isom_mul_carrierEquiv dp9Isom_inv_carrierEquiv

private theorem zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b; decide

private theorem bitVal_sq (b : ZMod 2) : bitVal b ^ 2 = bitVal b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private theorem dp9Coord_eq_of_parts {x y : dp9Lattice}
    (h0 : dp9Coord x 0 = dp9Coord y 0) (h1 : dp9Coord x 1 = dp9Coord y 1)
    (hm : ∀ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) = dp9Coord y (Fin.natAdd 2 i)) : x = y := by
  apply dp9Coord.injective; ext j; fin_cases j
  · exact h0
  · exact h1
  · exact hm 0
  · exact hm 1
  · exact hm 2
  · exact hm 3
  · exact hm 4
  · exact hm 5
  · exact hm 6
  · exact hm 7

/-! ### 3. Weyl Reflections, Root Sets $R_\pm$ vs. $R_\pm^{\mathrm{aff}}$, and Conjugation -/

private noncomputable def weylLin (r : dp9Lattice) : dp9Lattice →ₗ[ℤ] dp9Lattice :=
  LinearMap.id + (dp9Lattice.integralForm.flip r).smulRight r

private theorem weylLin_apply (r x : dp9Lattice) :
    weylLin r x = x + dp9Lattice.integralForm x r • r := rfl

private theorem weylLin_involutive {r : dp9Lattice} (hr : dp9Lattice.integralNorm r = -2)
    (x : dp9Lattice) : weylLin r (weylLin r x) = x := by
  have hrr : dp9Lattice.integralForm r r = -2 := by rwa [← IntegralLattice.integralNorm_apply]
  rw [weylLin_apply, weylLin_apply, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    hrr, zsmul_eq_mul, Int.cast_id]
  have hc : dp9Lattice.integralForm x r +
      (dp9Lattice.integralForm x r + dp9Lattice.integralForm x r * -2) = 0 := by ring
  rw [add_assoc, ← add_smul, hc, zero_smul, add_zero]

/-- Picard–Lefschetz / Weyl reflection $w_\alpha \in \mathrm{Isometry}(I_{1,9}, I_{1,9})$ along a
$(-2)$-root $\alpha \in I_{1,9}$ ($\alpha^2 = -2$), given by $w_\alpha(\Gamma) = \Gamma +
(\alpha \cdot \Gamma)\alpha$. -/
noncomputable def weylReflection (r : dp9Lattice) (hr : dp9Lattice.integralNorm r = -2) :
    IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  IntegralLattice.Isometry.ofCarrierEquiv
    { weylLin r with
      invFun := weylLin r
      left_inv := weylLin_involutive hr
      right_inv := weylLin_involutive hr }
    (fun x y ↦ by
      have hrr : dp9Lattice.integralForm r r = -2 := by
        rwa [← IntegralLattice.integralNorm_apply]
      change dp9Lattice.integralForm (weylLin r x) (weylLin r y) = dp9Lattice.integralForm x y
      rw [weylLin_apply, weylLin_apply]
      simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, hrr, zsmul_eq_mul,
        Int.cast_id, dp9Lattice.isSymm_integralForm.eq r y]
      ring)

@[simp]
theorem weylReflection_carrierEquiv_apply (r : dp9Lattice) (hr : dp9Lattice.integralNorm r = -2)
    (x : dp9Lattice) :
    (weylReflection r hr).carrierEquiv x = x + dp9Lattice.integralForm r x • r := by
  simp [weylReflection, weylLin_apply, dp9Lattice.isSymm_integralForm.eq x r]

@[simp]
theorem weylReflection_mul_self (r : dp9Lattice) (hr : dp9Lattice.integralNorm r = -2) :
    weylReflection r hr * weylReflection r hr = 1 := by
  apply dp9Isom_ext; intro x
  have h := weylLin_involutive hr x
  simpa [weylLin_apply, dp9Lattice.isSymm_integralForm.eq _ r] using h

theorem weylReflection_neg (r : dp9Lattice) (hr : dp9Lattice.integralNorm r = -2) :
    weylReflection (-r) (by simpa using hr) = weylReflection r hr := by
  apply dp9Isom_ext; intro x; simp [smul_neg, neg_smul]

/-- The reflection $w_{\alpha_1}$ along $\alpha_1 = \Sigma - F$ coincides with $\mu_s$. -/
theorem weylReflection_e8SimpleRoot_zero_eq_muS :
    weylReflection (e8SimpleRoot 0)
      (by rw [IntegralLattice.integralNorm_apply, integralForm_e8SimpleRoot]; decide) = muS := by
  apply dp9Isom_ext; intro x
  conv_lhs => rw [eq_ruling_matter_comb x]
  conv_rhs => rw [eq_ruling_matter_comb x]
  simp only [map_add, map_zsmul, map_sum, weylReflection_carrierEquiv_apply,
    muS_carrierEquiv_rulingFiber, muS_carrierEquiv_rulingSection, muS_carrierEquiv_matterCurve,
    e8SimpleRoot_zero]
  have hF : dp9Lattice.integralForm (rulingSection - rulingFiber) rulingFiber = 1 := by
    simp [map_sub, LinearMap.sub_apply]
  have hS : dp9Lattice.integralForm (rulingSection - rulingFiber) rulingSection = -1 := by
    simp [map_sub, LinearMap.sub_apply]
  have hM : ∀ i : Fin 8,
      dp9Lattice.integralForm (rulingSection - rulingFiber) (matterCurve i) = 0 := fun i ↦ by
    simp [map_sub, LinearMap.sub_apply]
  simp only [hF, hS, hM, one_smul, neg_one_smul, zero_smul, add_zero]
  abel_nf

/-- Conjugation formula $f w_r f^{-1} = w_{f(r)}$ for any lattice isometry $f$. -/
theorem weylReflection_conj (f : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (r : dp9Lattice) (hr : dp9Lattice.integralNorm r = -2) :
    f * weylReflection r hr * f⁻¹ =
      weylReflection (f.carrierEquiv r)
        (by rw [IntegralLattice.integralNorm_apply, f.carrierEquiv_map_integralForm,
              ← IntegralLattice.integralNorm_apply, hr]) := by
  apply dp9Isom_ext; intro x
  simp only [dp9Isom_mul_carrierEquiv, dp9Isom_inv_carrierEquiv,
    weylReflection_carrierEquiv_apply, map_add, map_zsmul]
  have hfx : f.carrierEquiv (f.symm.carrierEquiv x) = x := by
    rw [IntegralLattice.Isometry.carrierEquiv_symm, LinearEquiv.apply_symm_apply]
  have hform :
      dp9Lattice.integralForm r (f.symm.carrierEquiv x) =
        dp9Lattice.integralForm (f.carrierEquiv r) x := by
    conv_rhs => rw [← hfx]
    exact (f.carrierEquiv_map_integralForm r (f.symm.carrierEquiv x)).symm
  rw [hfx, hform]

/-- Commutativity $[w_\beta, \mu_{t,4}] = 1$ for every $(-2)$-root $\beta \in \Lambda_{D_8}$,
since $\mu_{t,4}$ acts as $-\mathrm{id}$ on $\Lambda_{D_8}$. -/
theorem weylReflection_comm_muTN_four {b : dp9Lattice} (hb : b ∈ d8Submodule)
    (hnorm : dp9Lattice.integralNorm b = -2) :
    weylReflection b hnorm * muTN 4 = muTN 4 * weylReflection b hnorm := by
  have hb_neg : (muTN 4).carrierEquiv b = -b := by
    have hF4 : (muTN 4).carrierEquiv rulingFiber = rulingFiber := by
      rw [muTN_eq_muTVec, muTVec_carrierEquiv_rulingFiber]
    have hM4 : ∀ k : Fin 8,
        (muTN 4).carrierEquiv (matterCurve k) = rulingFiber - matterCurve k := by
      intro k; rw [muTN_eq_muTVec, muTVec_carrierEquiv_matterCurve]
      have hi : (prefixBitVector 4).1 k = 1 := by fin_cases k <;> decide
      simp [hi]
    have hdiff : ∀ i j : Fin 8,
        (muTN 4).carrierEquiv (matterCurve i - matterCurve j) =
          -(matterCurve i - matterCurve j) := fun i j ↦ by
      rw [map_sub, hM4, hM4]; abel
    have hD8 : ∀ i : Fin 8, (muTN 4).carrierEquiv (d8SimpleRoot i) = -d8SimpleRoot i := by
      intro i
      fin_cases i <;> (rw [d8SimpleRoot_apply, boxSimpleRoot_def]; dsimp only [Fin.succ])
      · exact hdiff 1 0
      · exact hdiff 2 1
      · exact hdiff 3 2
      · exact hdiff 4 3
      · exact hdiff 5 4
      · exact hdiff 6 5
      · exact hdiff 7 6
      · rw [map_sub, map_sub, hF4, hM4, hM4]; abel
    have hb_sum : b = ∑ i : Fin 8, d8SimpleRootBasis.repr ⟨b, hb⟩ i • d8SimpleRoot i := by
      have h := congrArg Subtype.val (d8SimpleRootBasis.sum_repr ⟨b, hb⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul, coe_d8SimpleRootBasis] using h
    conv_lhs => rw [hb_sum]
    rw [map_sum]
    conv_rhs => rw [hb_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, hD8 i, smul_neg]
  have hconj := weylReflection_conj (muTN 4) b hnorm
  have hinv : (muTN 4)⁻¹ = muTN 4 := inv_eq_of_mul_eq_one_right (muTN_mul_self 4)
  rw [hinv] at hconj
  have hneg_eq :
      weylReflection ((muTN 4).carrierEquiv b)
        (by rw [IntegralLattice.integralNorm_apply, (muTN 4).carrierEquiv_map_integralForm,
              ← IntegralLattice.integralNorm_apply, hnorm]) =
      weylReflection b hnorm := by
    apply dp9Isom_ext; intro x; simp [hb_neg, smul_neg, neg_smul]
  rw [hneg_eq] at hconj
  calc
    weylReflection b hnorm * muTN 4 =
        (muTN 4 * weylReflection b hnorm * muTN 4) * muTN 4 := by rw [hconj]
    _ = muTN 4 * weylReflection b hnorm * (muTN 4 * muTN 4) := by simp only [mul_assoc]
    _ = muTN 4 * weylReflection b hnorm := by rw [muTN_mul_self, mul_one]

/-- The positive strict $E_8$ root subset $R_+ = \{ \alpha \in \Lambda_{E_8} \mid \alpha^2 = -2,\
\alpha \cdot F = 1 \}$ of cardinality $64$. -/
def e8RootPlus : Set dp9Lattice :=
  { r | r ∈ e8Submodule ∧ dp9Lattice.integralNorm r = -2 ∧
      dp9Lattice.integralForm r rulingFiber = 1 }

/-- The negative strict $E_8$ root subset $R_- = \{ \alpha \in \Lambda_{E_8} \mid \alpha^2 = -2,\
\alpha \cdot F = -1 \}$ of cardinality $64$. -/
def e8RootMinus : Set dp9Lattice :=
  { r | r ∈ e8Submodule ∧ dp9Lattice.integralNorm r = -2 ∧
      dp9Lattice.integralForm r rulingFiber = -1 }

theorem mem_e8RootPlus_iff (r : dp9Lattice) :
    r ∈ e8RootPlus ↔
      r ∈ e8Submodule ∧ dp9Lattice.integralNorm r = -2 ∧
        dp9Lattice.integralForm r rulingFiber = 1 := by rfl

theorem mem_e8RootMinus_iff (r : dp9Lattice) :
    r ∈ e8RootMinus ↔
      r ∈ e8Submodule ∧ dp9Lattice.integralNorm r = -2 ∧
        dp9Lattice.integralForm r rulingFiber = -1 := by rfl

/-- The positive affine root subset $R_+^{\mathrm{aff}} = \{ \alpha \in E^\perp \mid \alpha^2 = -2,\
\alpha \cdot F = 1 \}$ of cardinality $128$, bijective to $\mathcal{S}$. -/
def affineRootPlus : Set dp9Lattice :=
  { r | r ∈ affineE8Submodule ∧ dp9Lattice.integralNorm r = -2 ∧
      dp9Lattice.integralForm r rulingFiber = 1 }

/-- The negative affine root subset $R_-^{\mathrm{aff}} = \{ \alpha \in E^\perp \mid \alpha^2 = -2,\
\alpha \cdot F = -1 \}$ of cardinality $128$, bijective to $\mathcal{S}$. -/
def affineRootMinus : Set dp9Lattice :=
  { r | r ∈ affineE8Submodule ∧ dp9Lattice.integralNorm r = -2 ∧
      dp9Lattice.integralForm r rulingFiber = -1 }

theorem mem_affineRootPlus_iff (r : dp9Lattice) :
    r ∈ affineRootPlus ↔
      r ∈ affineE8Submodule ∧ dp9Lattice.integralNorm r = -2 ∧
        dp9Lattice.integralForm r rulingFiber = 1 := by rfl

theorem mem_affineRootMinus_iff (r : dp9Lattice) :
    r ∈ affineRootMinus ↔
      r ∈ affineE8Submodule ∧ dp9Lattice.integralNorm r = -2 ∧
        dp9Lattice.integralForm r rulingFiber = -1 := by rfl

theorem mem_affineE8_of_mem_affineRootPlus {r : dp9Lattice} (hr : r ∈ affineRootPlus) :
    r ∈ affineE8Submodule := by rcases hr with ⟨hE, _, _⟩; exact hE

theorem integralNorm_of_mem_affineRootPlus {r : dp9Lattice} (hr : r ∈ affineRootPlus) :
    dp9Lattice.integralNorm r = -2 := by rcases hr with ⟨_, hn, _⟩; exact hn

theorem mem_affineE8_of_mem_affineRootMinus {r : dp9Lattice} (hr : r ∈ affineRootMinus) :
    r ∈ affineE8Submodule := by rcases hr with ⟨hE, _, _⟩; exact hE

theorem integralNorm_of_mem_affineRootMinus {r : dp9Lattice} (hr : r ∈ affineRootMinus) :
    dp9Lattice.integralNorm r = -2 := by rcases hr with ⟨_, hn, _⟩; exact hn

/-- Explicit root parameterization $\alpha_+(\mathbf{n}) = \Sigma + (\frac{1}{2}|\mathbf{n}| - 1)F
- \sum_{i=1}^8 n_i M_i$ for $\mathbf{n} \in \mathcal{S}$. -/
noncomputable def affineRootPlusOfVec (v : evenBitVectors) : dp9Lattice :=
  rulingSection + (bitHalfWeight v - 1) • rulingFiber -
    ∑ i : Fin 8, bitVal (v.1 i) • matterCurve i

theorem affineRootPlusOfVec_apply (v : evenBitVectors) :
    affineRootPlusOfVec v =
      rulingSection + (bitHalfWeight v - 1) • rulingFiber -
        ∑ i : Fin 8, bitVal (v.1 i) • matterCurve i := by
  unfold affineRootPlusOfVec; rfl

/-- Explicit root parameterization $\alpha_-(\mathbf{n}) = -\alpha_+(\mathbf{n})$ for
$\mathbf{n} \in \mathcal{S}$. -/
noncomputable def affineRootMinusOfVec (v : evenBitVectors) : dp9Lattice :=
  -affineRootPlusOfVec v

private theorem dp9Coord_affineRootPlusOfVec (v : evenBitVectors) :
    dp9Coord (affineRootPlusOfVec v) 0 = bitHalfWeight v - 1 ∧
      dp9Coord (affineRootPlusOfVec v) 1 = 1 ∧
      ∀ i : Fin 8, dp9Coord (affineRootPlusOfVec v) (Fin.natAdd 2 i) = -bitVal (v.1 i) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simp [affineRootPlusOfVec, Fin.sum_univ_eight]
  · simp [affineRootPlusOfVec, Fin.sum_univ_eight]
  · fin_cases i <;> simp [affineRootPlusOfVec, Fin.sum_univ_eight]

theorem affineRootPlusOfVec_mem (v : evenBitVectors) :
    affineRootPlusOfVec v ∈ affineRootPlus := by
  obtain ⟨hc0, hc1, hcm⟩ := dp9Coord_affineRootPlusOfVec v
  rw [mem_affineRootPlus_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_affineE8Submodule_iff, dp9Lattice_integralForm_apply, hc0, hc1]
    simp only [dp9Coord_ellipticFiber, hcm]
    simp only [Fin.sum_univ_eight, Fin.natAdd]; norm_num
    have hsum := two_mul_bitHalfWeight v
    simp only [Fin.sum_univ_eight] at hsum; linarith
  · rw [dp9Lattice_integralNorm_apply, hc0, hc1]
    have hsq : ∀ i : Fin 8, dp9Coord (affineRootPlusOfVec v) (Fin.natAdd 2 i) ^ 2 =
        bitVal (v.1 i) := fun i ↦ by rw [hcm i, neg_sq, bitVal_sq]
    simp only [hsq, ← two_mul_bitHalfWeight v]; ring
  · rw [dp9Lattice_integralForm_apply, hc0, hc1]; simp [Fin.sum_univ_eight]

/-- Genuine-carrier counterexample showing $R_+ \subsetneq R_+^{\mathrm{aff}}$: for
$\mathbf{n} = (1, 1, 0, 0, 0, 0, 0, 0) \in \mathcal{S}$,
$\alpha_+(\mathbf{n}) = \Sigma - M_1 - M_2$ lies in $R_+^{\mathrm{aff}}$ ($E^\perp$) and satisfies
$N(\alpha_+(\mathbf{n})) \in E_8$, yet $(\Sigma - M_1 - M_2) \cdot \sigma_0 = 1 \neq 0$, so
$\Sigma - M_1 - M_2 \notin \Lambda_{E_8}$. -/
theorem sigma_sub_m1_m2_not_mem_e8Submodule :
    let v : evenBitVectors :=
      ⟨![1, 1, 0, 0, 0, 0, 0, 0], (mem_evenBitVectors_iff _).mpr (by decide)⟩
    affineRootPlusOfVec v = rulingSection - matterCurve 0 - matterCurve 1 ∧
      affineRootPlusOfVec v ∈ affineRootPlus ∧
      weightMap (affineRootPlusOfVec v) ∈ fieldTheoryE8Lattice ∧
      affineRootPlusOfVec v ∉ e8Submodule := by
  intro v
  have hv_eq : affineRootPlusOfVec v = rulingSection - matterCurve 0 - matterCurve 1 := by
    obtain ⟨hc0, hc1, hcm⟩ := dp9Coord_affineRootPlusOfVec v
    have hw : bitHalfWeight v = 1 := by decide
    have hbv : ∀ i : Fin 8, bitVal (v.1 i) = if i.val < 2 then 1 else 0 := by decide
    refine dp9Coord_eq_of_parts ?_ ?_ (fun i ↦ ?_)
    · simp [hc0, hw]
    · simp [hc1]
    · rw [hcm i, hbv i]; fin_cases i <;> (dsimp only; simp)
  refine ⟨hv_eq, affineRootPlusOfVec_mem v, ?_, ?_⟩
  · rw [hv_eq, mem_fieldTheoryE8Lattice_iff, mem_so16WeightLattice_iff]
    refine ⟨Or.inr fun i ↦ ?_, -1, ?_⟩
    · fin_cases i
      · refine ⟨0, ?_⟩; simp [basicFluxTubeWeight_apply]; norm_num
      · refine ⟨0, ?_⟩; simp [basicFluxTubeWeight_apply]; norm_num
      all_goals
        refine ⟨-1, ?_⟩; simp [basicFluxTubeWeight_apply]; norm_num
    · simp [Fin.sum_univ_eight, basicFluxTubeWeight_apply]; ring
  · rw [hv_eq, mem_e8Submodule_iff]
    intro ⟨_, hσ⟩
    rw [dp9Lattice_integralForm_apply] at hσ
    simp [Fin.sum_univ_eight] at hσ

private theorem zmod2_of_zero_or_one {d : ℤ} (hd : d = 0 ∨ d = 1) :
    bitVal (d : ZMod 2) = d := by rcases hd with rfl | rfl <;> decide

private noncomputable def affineRootPlusInv (r : dp9Lattice) (hr : r ∈ affineRootPlus) :
    evenBitVectors :=
  ⟨fun i ↦ Int.cast (-dp9Coord r (Fin.natAdd 2 i)), by
    obtain ⟨hE, _, hF⟩ := (mem_affineRootPlus_iff r).mp hr
    rw [mem_affineE8Submodule_iff, dp9Lattice_integralForm_apply] at hE
    rw [dp9Lattice_integralForm_apply] at hF
    simp only [dp9Coord_rulingFiber, dp9Coord_ellipticFiber, Fin.sum_univ_eight,
      Fin.natAdd] at hE hF
    norm_num at hE hF
    rw [mem_evenBitVectors_iff]
    have hsum : ∑ i : Fin 8, -dp9Coord r (Fin.natAdd 2 i) = 2 * dp9Coord r 0 + 2 := by
      simp only [Fin.sum_univ_eight, Fin.natAdd]; norm_num; linarith
    have hcast : (∑ i : Fin 8, Int.cast (-dp9Coord r (Fin.natAdd 2 i))) =
        (Int.cast (∑ i : Fin 8, -dp9Coord r (Fin.natAdd 2 i)) : ZMod 2) := by push_cast; rfl
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [hcast, hsum]; push_cast; simp [h2]⟩

/-- Bijection $\mathcal{S} \simeq R_+^{\mathrm{aff}}$ sending $\mathbf{n} \mapsto
\alpha_+(\mathbf{n})$. -/
noncomputable def affineRootPlusEquiv : evenBitVectors ≃ affineRootPlus where
  toFun v := ⟨affineRootPlusOfVec v, affineRootPlusOfVec_mem v⟩
  invFun r := affineRootPlusInv r.1 r.2
  left_inv v := by
    ext i
    change Int.cast (-dp9Coord (affineRootPlusOfVec v) (Fin.natAdd 2 i)) = v.1 i
    rw [(dp9Coord_affineRootPlusOfVec v).2.2 i, neg_neg]
    rcases zmod2_eq_zero_or_one (v.1 i) with h | h <;> (rw [h]; decide)
  right_inv := fun ⟨r, hr⟩ ↦ by
    apply Subtype.ext
    change affineRootPlusOfVec (affineRootPlusInv r hr) = r
    obtain ⟨hE, hnorm, hF⟩ := (mem_affineRootPlus_iff r).mp hr
    rw [mem_affineE8Submodule_iff, dp9Lattice_integralForm_apply] at hE
    rw [dp9Lattice_integralNorm_apply] at hnorm
    rw [dp9Lattice_integralForm_apply] at hF
    simp only [dp9Coord_rulingFiber, dp9Coord_ellipticFiber, Fin.sum_univ_eight,
      Fin.natAdd] at hE hF
    norm_num at hE hF
    have hc1 : dp9Coord r 1 = 1 := by linarith
    set d : Fin 8 → ℤ := fun i ↦ -dp9Coord r (Fin.natAdd 2 i)
    have hd_sum_eq_sq : ∑ i : Fin 8, d i * (1 - d i) = 0 := by
      have hsub : ∀ i : Fin 8,
          d i * (1 - d i) =
            -dp9Coord r (Fin.natAdd 2 i) - dp9Coord r (Fin.natAdd 2 i) ^ 2 := fun i ↦ by
        dsimp [d]; ring
      simp only [hsub, Fin.sum_univ_eight, Fin.natAdd]
      rw [hc1] at hE hnorm
      simp only [Fin.sum_univ_eight, Fin.natAdd] at hnorm
      norm_num at hnorm ⊢
      linarith
    have hd_nonpos : ∀ i : Fin 8, d i * (1 - d i) ≤ 0 := fun i ↦ by
      by_cases h0 : d i ≤ 0
      · exact mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hd01 : ∀ i : Fin 8, d i = 0 ∨ d i = 1 := fun i ↦ by
      have hi0 : d i * (1 - d i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hd_nonpos j).mp hd_sum_eq_sq i
          (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi0 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hbv : ∀ i : Fin 8, bitVal ((affineRootPlusInv r hr).1 i) = d i :=
      fun i ↦ zmod2_of_zero_or_one (hd01 i)
    have hc0 : dp9Coord r 0 = bitHalfWeight (affineRootPlusInv r hr) - 1 := by
      have h2 := two_mul_bitHalfWeight (affineRootPlusInv r hr)
      simp only [hbv, d, Fin.sum_univ_eight, Fin.natAdd] at h2
      norm_num at h2; linarith
    conv_rhs => rw [eq_ruling_matter_comb r]
    rw [hc0, hc1, one_smul, affineRootPlusOfVec]
    have hm : (∑ i : Fin 8, dp9Coord r (Fin.natAdd 2 i) • matterCurve i) =
        -∑ i : Fin 8, bitVal ((affineRootPlusInv r hr).1 i) • matterCurve i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbv i]; simp [d]
    rw [hm]; abel

theorem coe_affineRootPlusEquiv (v : evenBitVectors) :
    (affineRootPlusEquiv v : dp9Lattice) = affineRootPlusOfVec v := by simp [affineRootPlusEquiv]

/-- Bijection $\mathcal{S} \simeq R_-^{\mathrm{aff}}$ via $\mathbf{n} \mapsto
-\alpha_+(\mathbf{n})$. -/
noncomputable def affineRootMinusEquiv : evenBitVectors ≃ affineRootMinus where
  toFun v := ⟨affineRootMinusOfVec v, by
    obtain ⟨hE, hn, hF⟩ := (mem_affineRootPlus_iff _).mp (affineRootPlusOfVec_mem v)
    rw [mem_affineRootMinus_iff]
    refine ⟨affineE8Submodule.neg_mem hE, ?_, ?_⟩
    · rw [affineRootMinusOfVec, IntegralLattice.integralNorm_neg, hn]
    · rw [affineRootMinusOfVec, map_neg, LinearMap.neg_apply, hF]⟩
  invFun r := affineRootPlusEquiv.symm ⟨-r.1, by
    obtain ⟨hE, hn, hF⟩ := (mem_affineRootMinus_iff r.1).mp r.2
    rw [mem_affineRootPlus_iff]
    exact ⟨affineE8Submodule.neg_mem hE, by rw [IntegralLattice.integralNorm_neg, hn],
      by simp [hF]⟩⟩
  left_inv v := by
    apply affineRootPlusEquiv.injective
    apply Subtype.ext
    rw [affineRootPlusEquiv.apply_symm_apply]
    change -affineRootMinusOfVec v = affineRootPlusOfVec v
    simp [affineRootMinusOfVec]
  right_inv r := by
    ext1
    have hneg : -r.1 ∈ affineRootPlus := by
      obtain ⟨hE, hn, hF⟩ := (mem_affineRootMinus_iff r.1).mp r.2
      rw [mem_affineRootPlus_iff]
      exact ⟨affineE8Submodule.neg_mem hE, by rw [IntegralLattice.integralNorm_neg, hn],
        by simp [hF]⟩
    have h := congrArg Subtype.val (affineRootPlusEquiv.apply_symm_apply ⟨-r.1, hneg⟩)
    change -((affineRootPlusEquiv (affineRootPlusEquiv.symm ⟨-r.1, hneg⟩)).1) = r.1
    rw [h, neg_neg]

/-- An affine root $\alpha_+(\mathbf{n}) \in R_+^{\mathrm{aff}}$ belongs to the strict $E_8$
sublattice $\Lambda_{E_8}$ (`e8RootPlus`) if and only if $n_1 = 0$ ($64$ roots). -/
theorem affineRootPlusOfVec_mem_e8RootPlus_iff (v : evenBitVectors) :
    affineRootPlusOfVec v ∈ e8RootPlus ↔ v.1 0 = 0 := by
  obtain ⟨hE, hn, hF⟩ := (mem_affineRootPlus_iff _).mp (affineRootPlusOfVec_mem v)
  rw [mem_e8RootPlus_iff, mem_e8Submodule_iff]
  simp only [(mem_affineE8Submodule_iff _).mp hE, hn, hF, and_true]
  rw [true_and, dp9Lattice_integralForm_apply]
  have hcm := (dp9Coord_affineRootPlusOfVec v).2.2 0
  simp only [Fin.sum_univ_eight]; norm_num [Fin.natAdd] at hcm ⊢
  rw [hcm]
  rcases zmod2_eq_zero_or_one (v.1 0) with h | h <;> (rw [h]; decide)

private theorem e8SimpleRoot_mem_span_e8RootSet (i : Fin 8) :
    e8SimpleRoot i ∈ Submodule.span ℤ (e8RootPlus ∪ e8RootMinus) := by
  have hmem_plus : ∀ w : evenBitVectors, w.1 0 = 0 →
      affineRootPlusOfVec w ∈ Submodule.span ℤ (e8RootPlus ∪ e8RootMinus) := fun w hw ↦
    Submodule.subset_span (Or.inl ((affineRootPlusOfVec_mem_e8RootPlus_iff w).mpr hw))
  let pairVec (a b : Fin 8) (hab : a ≠ b) : evenBitVectors :=
    ⟨fun k ↦ if k = a ∨ k = b then 1 else 0, by
      rw [mem_evenBitVectors_iff, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const,
        show Finset.univ.filter (fun k : Fin 8 ↦ k = a ∨ k = b) = {a, b} by ext; simp,
        Finset.card_pair hab, nsmul_one, Nat.cast_ofNat]
      decide⟩
  have hpair_bv : ∀ (a b : Fin 8) (hab : a ≠ b) (idx : Fin 8),
      bitVal ((pairVec a b hab).1 idx) = if idx = a ∨ idx = b then 1 else 0 := by
    intro a b hab idx
    dsimp [pairVec]
    split_ifs <;> simp
  have hpair_hw : ∀ (a b : Fin 8) (hab : a ≠ b), bitHalfWeight (pairVec a b hab) = 1 := by
    intro a b hab
    have h2 := two_mul_bitHalfWeight (pairVec a b hab)
    simp only [hpair_bv] at h2
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      show Finset.univ.filter (fun k : Fin 8 ↦ k = a ∨ k = b) = {a, b} by ext; simp,
      Finset.card_pair hab, nsmul_one, Nat.cast_ofNat] at h2
    omega
  let w0 : evenBitVectors := ⟨![0, 0, 0, 0, 0, 0, 0, 0], (mem_evenBitVectors_iff _).mpr (by decide)⟩
  have heq_sub : ∀ (y : dp9Lattice) {u v : evenBitVectors},
      bitHalfWeight u = 1 → bitHalfWeight v = 1 →
      (∀ idx : Fin 8, dp9Coord y (Fin.natAdd 2 idx) = -bitVal (u.1 idx) + bitVal (v.1 idx)) →
      dp9Coord y 0 = 0 → dp9Coord y 1 = 0 →
      y = affineRootPlusOfVec u - affineRootPlusOfVec v := by
    intro y u v hu hv hm hc0 hc1
    obtain ⟨u0, u1, um⟩ := dp9Coord_affineRootPlusOfVec u
    obtain ⟨v0, v1, vm⟩ := dp9Coord_affineRootPlusOfVec v
    refine dp9Coord_eq_of_parts (by simp [u0, v0, hu, hv, hc0]) (by simp [u1, v1, hc1])
      fun idx ↦ by simp [um idx, vm idx, hm idx]
  have hn0 : ∀ k : Fin 8, (0 : Fin 10) ≠ Fin.natAdd 2 k := by decide
  have hn1 : ∀ k : Fin 8, (1 : Fin 10) ≠ Fin.natAdd 2 k := by decide
  have hdiff : ∀ (m p a b c d : Fin 8) (hab : a ≠ b) (hcd : c ≠ d),
      (pairVec a b hab).1 0 = 0 → (pairVec c d hcd).1 0 = 0 →
      (∀ idx : Fin 8, dp9Coord (matterCurve m - matterCurve p) (Fin.natAdd 2 idx) =
        -bitVal ((pairVec a b hab).1 idx) + bitVal ((pairVec c d hcd).1 idx)) →
      matterCurve m - matterCurve p ∈ Submodule.span ℤ (e8RootPlus ∪ e8RootMinus) := by
    intro m p a b c d hab hcd ha0 hc0 hm
    rw [heq_sub (matterCurve m - matterCurve p) (hpair_hw a b hab) (hpair_hw c d hcd) hm
      (by simp [hn0]) (by simp [hn1])]
    exact Submodule.sub_mem _ (hmem_plus _ ha0) (hmem_plus _ hc0)
  fin_cases i <;> (rw [e8SimpleRoot_apply, affineE8SimpleRoot_def]; dsimp only)
  · have heq : rulingSection - rulingFiber = affineRootPlusOfVec w0 := by
      obtain ⟨c0, c1, cm⟩ := dp9Coord_affineRootPlusOfVec w0
      have hw0 : bitHalfWeight w0 = 0 := by decide
      have hb0 : ∀ idx : Fin 8, bitVal (w0.1 idx) = 0 := by decide
      refine dp9Coord_eq_of_parts (by simp [c0, hw0]) (by simp [c1]) fun idx ↦ ?_
      rw [cm idx, hb0 idx]; fin_cases idx <;> (dsimp only; simp)
    rw [heq]; exact hmem_plus w0 rfl
  · exact hdiff 7 6 5 6 5 7 (by decide) (by decide) (by decide) (by decide) fun idx ↦ by
      rw [hpair_bv 5 6 (by decide) idx, hpair_bv 5 7 (by decide) idx]
      fin_cases idx <;> (dsimp only; simp)
  · have heq : rulingFiber - matterCurve 6 - matterCurve 7 =
        affineRootPlusOfVec (pairVec 6 7 (by decide)) - affineRootPlusOfVec w0 := by
      obtain ⟨u0, u1, um⟩ := dp9Coord_affineRootPlusOfVec (pairVec 6 7 (by decide))
      obtain ⟨v0, v1, vm⟩ := dp9Coord_affineRootPlusOfVec w0
      have hw0 : bitHalfWeight w0 = 0 := by decide
      have hb0 : ∀ idx : Fin 8, bitVal (w0.1 idx) = 0 := by decide
      refine dp9Coord_eq_of_parts (by simp [u0, v0, hpair_hw, hw0]) (by simp [u1, v1]) fun idx ↦ ?_
      simp only [map_sub, Pi.sub_apply]
      rw [um idx, vm idx, hpair_bv 6 7 (by decide) idx, hb0 idx]
      fin_cases idx <;> (dsimp only; simp)
    rw [heq]; exact Submodule.sub_mem _ (hmem_plus _ (by decide)) (hmem_plus w0 rfl)
  · exact hdiff 6 5 5 7 6 7 (by decide) (by decide) (by decide) (by decide) fun idx ↦ by
      rw [hpair_bv 5 7 (by decide) idx, hpair_bv 6 7 (by decide) idx]
      fin_cases idx <;> (dsimp only; simp)
  · exact hdiff 5 4 4 7 5 7 (by decide) (by decide) (by decide) (by decide) fun idx ↦ by
      rw [hpair_bv 4 7 (by decide) idx, hpair_bv 5 7 (by decide) idx]
      fin_cases idx <;> (dsimp only; simp)
  · exact hdiff 4 3 3 7 4 7 (by decide) (by decide) (by decide) (by decide) fun idx ↦ by
      rw [hpair_bv 3 7 (by decide) idx, hpair_bv 4 7 (by decide) idx]
      fin_cases idx <;> (dsimp only; simp)
  · exact hdiff 3 2 2 7 3 7 (by decide) (by decide) (by decide) (by decide) fun idx ↦ by
      rw [hpair_bv 2 7 (by decide) idx, hpair_bv 3 7 (by decide) idx]
      fin_cases idx <;> (dsimp only; simp)
  · exact hdiff 2 1 1 7 2 7 (by decide) (by decide) (by decide) (by decide) fun idx ↦ by
      rw [hpair_bv 1 7 (by decide) idx, hpair_bv 2 7 (by decide) idx]
      fin_cases idx <;> (dsimp only; simp)

/-- Although $|R_+| = |R_-| = 64$ ($|R_+ \cup R_-| = 128$), the strict $E_8$ subset
$R = R_+ \cup R_- \subset \Lambda_{E_8}$ spans the entire $E_8$ root sublattice $\Lambda_{E_8}$
over $\mathbb{Z}$! -/
theorem span_e8RootSet_eq_e8Submodule :
    Submodule.span ℤ (e8RootPlus ∪ e8RootMinus) = e8Submodule := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro r (hr | hr)
    · exact ((mem_e8RootPlus_iff r).mp hr).1
    · exact ((mem_e8RootMinus_iff r).mp hr).1
  · intro x hx
    have hx_sum : x = ∑ i : Fin 8, e8SimpleRootBasis.repr ⟨x, hx⟩ i • e8SimpleRoot i := by
      have h := congrArg Subtype.val (e8SimpleRootBasis.sum_repr ⟨x, hx⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul, coe_e8SimpleRootBasis] using h
    rw [hx_sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (e8SimpleRoot_mem_span_e8RootSet i)

end Papers.arxiv_2608_21238
