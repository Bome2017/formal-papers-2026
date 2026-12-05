module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Jiefeng Liu, Liwen
   Zhang, "Hyper relative differential operators on Lie algebras", arXiv:2604.18927,
   https://arxiv.org/abs/2604.18927v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18927.Compatible

/-!
# Hyper Relative Differential Operators with $\varepsilon_1 \varepsilon_2 \varepsilon_3 = \pm 1$

Formalization of Section 4 of Sofiane Bouarroudj, Jiefeng Liu, and Liwen Zhang,
*Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`:

1. **The case $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$**: assuming `IsSMulRegular V (2 : ℕ)`,
   $(d_i, N_i)$ is a DN-structure (`IsHyperRDO.isDNStructure_self_of_prod_eq_one`),
   $(N_i \circ T_i, d_i)$ is a KD-structure, $(T_i, S_i, N_i)$ is a KN-structure, $h^\flat$ is a
   relative differential operator (`IsHyperRDO.isRelativeDiffOp_hFlat_of_prod_eq_one`),
   $(h^\flat, T_i \circ h^\flat)$, $(d_i, (h^\flat)^{-1} \circ d_i)$, and $(h^\flat, N_i)$ are
   DN-structures, $(T_i, h^\flat)$ and $((h^\flat)^{-1}, d_i)$ are KD-structures with associated
   KN-structures $((h^\flat)^{-1}, S_i, N_i)$, and $T_i$ is compatible with $(h^\flat)^{-1}$.
2. **The case $\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$**:
   `IsStrictHyperRDO` ($\varepsilon = (-1, -1, -1)$), `IsParaHyperRDO`
   ($\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$ and not all $\varepsilon_i = -1$), cyclic
   reduction to `stdParaEps R` $= (1, 1, -1)$, the characterization theorem `thm:equivalence` in
   terms of anticommuting complex/para-complex structures `h^\flat ∘ Iᵢ` (via `IsComplexOp` /
   `IsParaComplexOp` and `LinearMap.IsComplexLieStructure` / `IsParaComplexLieStructure`),
   and the induced `LinearMap.IsComplexProductLieStructure`.

## Main declarations

- `Papers.arxiv_2604_18927.IsHyperRDO.isDNStructure_self_of_prod_eq_one`,
  `IsHyperRDO.isKDStructure_comp_self_of_prod_eq_one`,
  `IsHyperRDO.isKNStructure_self_of_prod_eq_one`,
  `IsHyperRDO.isRelativeDiffOp_hFlat_of_prod_eq_one`,
  `IsHyperRDO.isDNStructure_hFlat_comp_inv_hFlat_of_prod_eq_one`,
  `IsHyperRDO.isDNStructure_comp_hFlatInv_of_prod_eq_one`,
  `IsHyperRDO.isDNStructure_hFlat_nijOp_of_prod_eq_one`,
  `IsHyperRDO.isKDStructure_inv_hFlat_of_prod_eq_one`,
  `IsHyperRDO.isKDStructure_hFlatInv_of_prod_eq_one`,
  `IsHyperRDO.isKNStructure_inv_hFlat_of_prod_eq_one`,
  `IsHyperRDO.isKNStructure_hFlatInv_comp_of_prod_eq_one`,
  `IsHyperRDO.isKNStructure_hFlatInv_of_prod_eq_one`,
  `IsHyperRDO.areCompatible_inv_hFlatInv_of_prod_eq_one`
- `Papers.arxiv_2604_18927.IsStrictHyperRDO`,
  `Papers.arxiv_2604_18927.IsParaHyperRDO`, `Papers.arxiv_2604_18927.stdParaEps`,
  `Papers.arxiv_2604_18927.IsParaHyperRDO.exists_cyclicShift_stdParaEps`,
  `Papers.arxiv_2604_18927.isStrictHyperRDO_iff_exists_complex`,
  `Papers.arxiv_2604_18927.isStrictHyperRDO_iff_exists_isComplexLieStructure`,
  `Papers.arxiv_2604_18927.isParaHyperRDO_std_iff_exists_paraComplex`,
  `Papers.arxiv_2604_18927.isParaHyperRDO_std_iff_exists_isParaComplexLieStructure`,
  `Papers.arxiv_2604_18927.IsParaHyperRDO.isComplexProductLieStructure_std`

## Source correspondence

Formalizes Section 4 (`sec:2cases`, lines 822–936: Propositions 4.1 and 4.4, Corollaries 4.2,
4.3, 4.5, and 4.6, Definition 4.7, and Theorem 4.8 `\label{thm:equivalence}`) of
`Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`)
under standard Lean axioms over arbitrary commutative rings.

## Formalization Notes

None. Section 4.1 explicitly carries `IsSMulRegular V (2 : ℕ)` (making the paper's standing
characteristic-not-$2$ assumption explicit over general commutative rings). In the proof of
Proposition 4.4, the concluding sentence writes $(h^\flat, T_i \circ h^\flat)$ in place of
$(d_i, (h^\flat)^{-1} \circ d_i)$ while establishing the latter statement.
-/

@[expose] public section

namespace Papers.arxiv_2604_18927

open PaperLib

private lemma zmod3_sub_one_ne_self_cases (i : ZMod 3) : i - 1 ≠ i := by
  have h : ∀ a : ZMod 3, a - 1 ≠ a := by decide
  exact h i

private lemma zmod3_add_one_ne_self_cases (i : ZMod 3) : i + 1 ≠ i := by
  have h : ∀ a : ZMod 3, a + 1 ≠ a := by decide
  exact h i

private lemma zmod3_sub_one_ne_add_one_cases (i : ZMod 3) : i - 1 ≠ i + 1 := by
  have h : ∀ a : ZMod 3, a - 1 ≠ a + 1 := by decide
  exact h i

private lemma zmod3_add_add_one_cases (i : ZMod 3) : i + 1 + 1 = i - 1 := by
  fin_cases i <;> decide

private lemma zmod3_sub_add_one_cases (i : ZMod 3) : i - 1 + 1 = i := by ring
private lemma zmod3_sub_sub_one_cases (i : ZMod 3) : i - 1 - 1 = i + 1 := by
  fin_cases i <;> decide
private lemma zmod3_add_sub_one_cases (i : ZMod 3) : i + 1 - 1 = i := by ring

private lemma eps_prod_eq_cyc {R : Type*} [CommRing R] (ε : ZMod 3 → R) (i : ZMod 3) :
    ε 1 * ε 2 * ε 3 = ε i * ε (i + 1) * ε (i - 1) := by
  fin_cases i
  · change ε 1 * ε 2 * ε 0 = ε 0 * ε 1 * ε 2; ring
  · change ε 1 * ε 2 * ε 0 = ε 1 * ε 2 * ε 0; ring
  · change ε 1 * ε 2 * ε 0 = ε 2 * ε 0 * ε 1; ring

/-! ### 1. Hyper Relative Differential Operators with $\varepsilon_1\varepsilon_2\varepsilon_3 = 1$
-/

section LinearIdentities

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]
  {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}

/-- Cyclic identity $T_i \circ h^\flat = \varepsilon_{i-1} N_i$ for any $\varepsilon$-hyper RDO. -/
theorem IsHyperRDO.inv_comp_hFlat_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    (d i).symm.toLinearMap ∘ₗ hFlat ε d = ε (i - 1) • nijOp d i := by
  have hc := (h.comp_nijOp_eq i).1.trans (h.comp_nijOp_eq i).2
  ext x
  have hx := congrArg (d i).symm (LinearMap.congr_fun hc x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearMap.smul_apply, map_smul] at hx
  have h2 := congrArg (ε (i - 1) • ·) hx.symm
  rw [smul_smul, h.eps_mul_self (i - 1), one_smul] at h2
  exact h2

/-- Cyclic identity $h^\flat \circ T_i = \varepsilon_i \varepsilon_{i+1} S_i$ for any
$\varepsilon$-hyper RDO. -/
theorem IsHyperRDO.hFlat_comp_inv_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    hFlat ε d ∘ₗ (d i).symm.toLinearMap = (ε i * ε (i + 1)) • dualNijOp d i := by
  have heq := congrArg (· ∘ₗ (d i).symm.toLinearMap) (h.hFlat_eq (i - 1))
  rw [zmod3_sub_sub_one_cases, zmod3_sub_add_one_cases, mul_comm (ε (i + 1)) (ε i),
    LinearMap.smul_comp, LinearMap.comp_assoc, LinearMap.comp_assoc] at heq
  have hdp : ((d i).toLinearMap ∘ₗ (d i).symm.toLinearMap) = LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.id_apply]
  rw [hdp, LinearMap.comp_id] at heq
  rwa [dualNijOp_def]

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$,
$h^\flat \circ T_i = \varepsilon_{i-1} S_i$. -/
theorem IsHyperRDO.hFlat_comp_inv_eq_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (i : ZMod 3) :
    hFlat ε d ∘ₗ (d i).symm.toLinearMap = ε (i - 1) • dualNijOp d i := by
  rw [h.hFlat_comp_inv_eq i]
  congr 1
  calc ε i * ε (i + 1)
      = ε i * ε (i + 1) * (ε (i - 1) * ε (i - 1)) := by rw [h.eps_mul_self (i - 1), mul_one]
    _ = (ε i * ε (i + 1) * ε (i - 1)) * ε (i - 1) := by ring
    _ = (ε 1 * ε 2 * ε 3) * ε (i - 1) := by rw [← eps_prod_eq_cyc ε i]
    _ = ε (i - 1) := by rw [hprod, one_mul]

/-- Cyclic identity $d_i \circ (h^\flat)^{-1} = \varepsilon_{i+1} S_i$ for any
$\varepsilon$-hyper RDO. -/
theorem IsHyperRDO.comp_hFlatInv_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    (d i).toLinearMap ∘ₗ hFlatInv ε d = ε (i + 1) • dualNijOp d i := by
  have hi := (h.inv_comp_dualNijOp_eq i).1.trans (h.inv_comp_dualNijOp_eq i).2
  ext v
  have hv := congrArg (fun w ↦ ε (i + 1) • d i w) (LinearMap.congr_fun hi v).symm
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, map_smul, smul_smul, h.eps_mul_self (i + 1), one_smul] at hv
  exact hv

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$,
$(h^\flat)^{-1} \circ d_i = \varepsilon_{i+1} N_i$. -/
theorem IsHyperRDO.hFlatInv_comp_eq_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (i : ZMod 3) :
    hFlatInv ε d ∘ₗ (d i).toLinearMap = ε (i + 1) • nijOp d i := by
  have hi := (h.inv_comp_dualNijOp_eq i).2
  rw [hprod, one_smul] at hi
  ext x
  have hx := congrArg (ε (i + 1) • ·) (LinearMap.congr_fun hi ((d i) x)).symm
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, smul_smul, h.eps_mul_self (i + 1), one_smul] at hx
  exact hx

end LinearIdentities

section ProdOne

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}

private def importantDefect (d : ZMod 3 → L ≃ₗ[R] V) (i : ZMod 3) (u v : V) : V :=
  dualNijOp d i ⁅(d i).symm u, v⁆ - dualNijOp d i ⁅(d i).symm v, u⁆ -
    ⁅(d i).symm u, dualNijOp d i v⁆ + ⁅(d i).symm v, dualNijOp d i u⁆

private lemma importantDefect_step (h : IsHyperRDO ε d) (i : ZMod 3) (u v : V) :
    importantDefect d i u v = -(ε i • importantDefect d (i + 1) u v) := by
  have hd_i : ∀ w : V, d (i - 1) ((d i).symm w) = dualNijOp d (i + 1) w := fun w ↦ by
    simp only [dualNijOp_apply, zmod3_add_add_one_cases, zmod3_add_sub_one_cases]
  have hd_ip1 : ∀ w : V, d (i - 1) ((d (i + 1)).symm w) = ε i • dualNijOp d i w := fun w ↦ by
    have hcomp := LinearMap.congr_fun (h.comp_inv_eq (i - 1) (i + 1)) w
    have hne1 : i + 1 ≠ i - 1 := (zmod3_sub_one_ne_add_one_cases i).symm
    have hne2 : i + 1 ≠ i := zmod3_add_one_ne_self_cases i
    rw [zmod3_sub_add_one_cases] at hcomp
    simp only [hne1, hne2, ↓reduceIte, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.smul_apply] at hcomp
    exact hcomp
  have hcross := (h.areCompatible_inv i (i + 1)).cross_eq u v
  simp only [LinearEquiv.coe_toLinearMap] at hcross
  have hd_cross := congrArg (d (i - 1)) hcross
  have hdrdo := isRelativeDiffOp_iff.mp (h.isRelativeDiffOp (i - 1))
  simp only [LinearEquiv.coe_toLinearMap] at hdrdo
  rw [map_add, map_add, hdrdo ((d i).symm u) ((d (i + 1)).symm v),
    hdrdo ((d (i + 1)).symm u) ((d i).symm v), map_sub, map_sub] at hd_cross
  simp_rw [hd_ip1, hd_i] at hd_cross
  simp only [map_sub, lie_smul, smul_sub] at hd_cross
  have hmul : ε i • importantDefect d i u v = -importantDefect d (i + 1) u v := by
    simp only [importantDefect, smul_add, smul_sub]
    apply sub_eq_zero.mp
    calc (ε i • dualNijOp d i ⁅(d i).symm u, v⁆ - ε i • dualNijOp d i ⁅(d i).symm v, u⁆ -
            ε i • ⁅(d i).symm u, dualNijOp d i v⁆ + ε i • ⁅(d i).symm v, dualNijOp d i u⁆) -
          (-(dualNijOp d (i + 1) ⁅(d (i + 1)).symm u, v⁆ -
              dualNijOp d (i + 1) ⁅(d (i + 1)).symm v, u⁆ -
              ⁅(d (i + 1)).symm u, dualNijOp d (i + 1) v⁆ +
              ⁅(d (i + 1)).symm v, dualNijOp d (i + 1) u⁆))
        = (dualNijOp d (i + 1) ⁅(d (i + 1)).symm u, v⁆ -
              dualNijOp d (i + 1) ⁅(d (i + 1)).symm v, u⁆ +
              (ε i • dualNijOp d i ⁅(d i).symm u, v⁆ -
                ε i • dualNijOp d i ⁅(d i).symm v, u⁆)) -
            (ε i • ⁅(d i).symm u, dualNijOp d i v⁆ - ⁅(d (i + 1)).symm v, dualNijOp d (i + 1) u⁆ +
              (⁅(d (i + 1)).symm u, dualNijOp d (i + 1) v⁆ -
                ε i • ⁅(d i).symm v, dualNijOp d i u⁆)) := by abel
      _ = 0 := by rw [← hd_cross, sub_self]
  have hfin := congrArg (ε i • ·) hmul
  rw [smul_smul, h.eps_mul_self i, one_smul, smul_neg] at hfin
  exact hfin

private lemma importantDefect_eq_zero (h : IsHyperRDO ε d) (hprod : ε 1 * ε 2 * ε 3 = 1)
    (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) (u v : V) :
    importantDefect d i u v = 0 := by
  have h1 := importantDefect_step h i u v
  have h2' := importantDefect_step h (i + 1) u v
  have h3 := importantDefect_step h (i - 1) u v
  rw [zmod3_add_add_one_cases] at h2'
  rw [zmod3_sub_add_one_cases] at h3
  have hcyc : importantDefect d i u v = -(importantDefect d i u v) := by
    calc importantDefect d i u v
        = -(ε i • -(ε (i + 1) • -(ε (i - 1) • importantDefect d i u v))) := by
          conv_lhs => rw [h1, h2', h3]
      _ = -((ε i * ε (i + 1) * ε (i - 1)) • importantDefect d i u v) := by
          simp only [smul_neg, neg_neg, smul_smul, mul_assoc]
      _ = -((ε 1 * ε 2 * ε 3) • importantDefect d i u v) := by
          rw [← eps_prod_eq_cyc ε i]
      _ = -(importantDefect d i u v) := by
          rw [hprod, one_smul]
  have hdouble : (2 : ℕ) • importantDefect d i u v = (2 : ℕ) • (0 : V) := by
    rw [two_nsmul, two_nsmul, add_zero]
    conv_lhs => rhs; rw [hcyc]
    exact add_neg_cancel _
  exact h2 hdouble

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$(d_i, N_i)$ is a DN-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isDNStructure_self_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsDNStructure (d i).toLinearMap (nijOp d i) := by
  refine ⟨h.isRelativeDiffOp i, h.isNijenhuisOp_nijOp i, ?_⟩
  have hcomp : (d i).toLinearMap ∘ₗ nijOp d i = dualNijOp d i ∘ₗ (d i).toLinearMap := by
    simpa only [hprod, one_smul] using (h.comp_nijOp_eq i).1
  rw [hcomp, isRelativeDiffOp_iff]
  intro x y
  have hd := isRelativeDiffOp_iff.mp (h.isRelativeDiffOp i) x y
  simp only [LinearEquiv.coe_toLinearMap] at hd
  have hdef := importantDefect_eq_zero h hprod h2 i (d i x) (d i y)
  simp only [importantDefect, LinearEquiv.symm_apply_apply] at hdef
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hd, map_sub]
  exact eq_of_sub_eq_zero (by rw [← hdef]; abel)

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$(K_i = N_i \circ T_i, d_i)$ is a KD-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isKDStructure_comp_self_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsKDStructure (nijOp d i ∘ₗ (d i).symm.toLinearMap) (d i).toLinearMap :=
  (h.isDNStructure_self_of_prod_eq_one hprod h2 i).toKDStructure (d i)

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$(T_i, S_i, N_i)$ is a KN-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isKNStructure_self_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsKNStructure (d i).symm.toLinearMap (dualNijOp d i) (nijOp d i) := by
  have hkn := (h.isKDStructure_comp_self_of_prod_eq_one hprod h2 i).toKNStructure
  have hdp := hkn.isDualNijenhuisPair
  have hN : (nijOp d i ∘ₗ (d i).symm.toLinearMap) ∘ₗ (d i).toLinearMap = nijOp d i := by
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have hS : (d i).toLinearMap ∘ₗ (nijOp d i ∘ₗ (d i).symm.toLinearMap) = dualNijOp d i := by
    have hcomp : (d i).toLinearMap ∘ₗ nijOp d i = dualNijOp d i ∘ₗ (d i).toLinearMap := by
      simpa only [hprod, one_smul] using (h.comp_nijOp_eq i).1
    rw [← LinearMap.comp_assoc, hcomp]
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [hN, hS] at hdp
  have hcomm : nijOp d i ∘ₗ (d i).symm.toLinearMap =
      (d i).symm.toLinearMap ∘ₗ dualNijOp d i := by
    simpa only [hprod, one_smul] using (h.inv_comp_dualNijOp_eq i).1.symm
  refine ⟨h.isKupershmidtOOperator i, hdp, hcomm, ?_⟩
  ext u v
  have hTS : ∀ w : V, nijOp d i ((d i).symm w) = (d i).symm (dualNijOp d i w) := fun w ↦ by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      LinearMap.congr_fun hcomm w
  have hdef := importantDefect_eq_zero h hprod h2 i u v
  simp only [importantDefect] at hdef
  simp only [deformedOOpBracket_apply, oOpBracket_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, hTS, map_sub]
  apply sub_eq_zero.mp
  calc (⁅(d i).symm (dualNijOp d i u), v⁆ - ⁅(d i).symm v, dualNijOp d i u⁆ +
          (⁅(d i).symm u, dualNijOp d i v⁆ - ⁅(d i).symm (dualNijOp d i v), u⁆) -
          (dualNijOp d i ⁅(d i).symm u, v⁆ - dualNijOp d i ⁅(d i).symm v, u⁆)) -
        (⁅(d i).symm (dualNijOp d i u), v⁆ - ⁅(d i).symm (dualNijOp d i v), u⁆)
      = -(dualNijOp d i ⁅(d i).symm u, v⁆ - dualNijOp d i ⁅(d i).symm v, u⁆ -
            ⁅(d i).symm u, dualNijOp d i v⁆ + ⁅(d i).symm v, dualNijOp d i u⁆) := by abel
    _ = 0 := by rw [hdef, neg_zero]

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$h^\flat : L \to V$ is a relative differential operator. -/
theorem IsHyperRDO.isRelativeDiffOp_hFlat_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) :
    IsRelativeDiffOp (hFlat ε d) := by
  have hk3 := (h.isKDStructure_comp_self_of_prod_eq_one hprod h2 0).1
  have hinv := (h.inv_comp_dualNijOp_eq 0).2
  rw [hprod, one_smul, zero_add] at hinv
  rw [hinv] at hk3
  have ho : LieModule.IsKupershmidtOOperator (hFlatInv ε d) := by
    simpa only [smul_smul, h.eps_mul_self 1, one_smul] using hk3.smul (ε 1)
  exact (isRelativeDiffOp_iff_isKupershmidtOOperator_symm h.hFlatEquiv).mpr ho

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$(h^\flat, T_i \circ h^\flat)$ is a DN-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isDNStructure_hFlat_comp_inv_hFlat_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsDNStructure (hFlat ε d) ((d i).symm.toLinearMap ∘ₗ hFlat ε d) := by
  have hN := h.inv_comp_hFlat_eq i
  have hcomp : hFlat ε d ∘ₗ ((d i).symm.toLinearMap ∘ₗ hFlat ε d) = ε i • (d i).toLinearMap := by
    rw [hN, LinearMap.comp_smul, (h.hFlat_comp_nijOp_eq i).1.trans (h.hFlat_comp_nijOp_eq i).2,
      smul_smul, show ε (i - 1) * (ε i * ε (i - 1)) = ε i * (ε (i - 1) * ε (i - 1)) by ring,
      h.eps_mul_self (i - 1), mul_one]
  refine ⟨h.isRelativeDiffOp_hFlat_of_prod_eq_one hprod h2, ?_, ?_⟩
  · rw [hN]
    simpa only [pow_one, zero_smul, add_zero] using (h.isNijenhuisOp_nijOp i).linearCombo_pow
      (ε (i - 1)) 0 1 0
  · rw [hcomp]
    exact (h.isRelativeDiffOp i).smul (ε i)

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$(d_i, (h^\flat)^{-1} \circ d_i)$ is a DN-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isDNStructure_comp_hFlatInv_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsDNStructure (d i).toLinearMap (hFlatInv ε d ∘ₗ (d i).toLinearMap) := by
  have hN := h.hFlatInv_comp_eq_of_prod_eq_one hprod i
  have hdn := h.isDNStructure_self_of_prod_eq_one hprod h2 i
  refine ⟨h.isRelativeDiffOp i, ?_, ?_⟩
  · rw [hN]
    simpa only [pow_one, zero_smul, add_zero] using (h.isNijenhuisOp_nijOp i).linearCombo_pow
      (ε (i + 1)) 0 1 0
  · rw [hN, LinearMap.comp_smul]
    exact hdn.2.2.smul (ε (i + 1))

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$(h^\flat, N_i)$ is a DN-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isDNStructure_hFlat_nijOp_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsDNStructure (hFlat ε d) (nijOp d i) := by
  have hdn := h.isDNStructure_hFlat_comp_inv_hFlat_of_prod_eq_one hprod h2 i
  rw [h.inv_comp_hFlat_eq i] at hdn
  refine ⟨hdn.1, h.isNijenhuisOp_nijOp i, ?_⟩
  simpa only [LinearMap.comp_smul, smul_smul, h.eps_mul_self (i - 1), one_smul] using
    hdn.2.2.smul (ε (i - 1))

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$(T_i, h^\flat)$ is a KD-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isKDStructure_inv_hFlat_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsKDStructure (d i).symm.toLinearMap (hFlat ε d) :=
  ⟨h.isKupershmidtOOperator i, h.isRelativeDiffOp_hFlat_of_prod_eq_one hprod h2,
    (h.isDNStructure_hFlat_comp_inv_hFlat_of_prod_eq_one hprod h2 i).2.2⟩

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$((h^\flat)^{-1}, d_i)$ is a KD-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isKDStructure_hFlatInv_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsKDStructure (hFlatInv ε d) (d i).toLinearMap :=
  ⟨(isRelativeDiffOp_iff_isKupershmidtOOperator_symm h.hFlatEquiv).mp
      (h.isRelativeDiffOp_hFlat_of_prod_eq_one hprod h2),
    h.isRelativeDiffOp i,
    (h.isDNStructure_comp_hFlatInv_of_prod_eq_one hprod h2 i).2.2⟩

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$(T_i, h^\flat \circ T_i, T_i \circ h^\flat)$ is a KN-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isKNStructure_inv_hFlat_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsKNStructure (d i).symm.toLinearMap (hFlat ε d ∘ₗ (d i).symm.toLinearMap)
      ((d i).symm.toLinearMap ∘ₗ hFlat ε d) :=
  (h.isKDStructure_inv_hFlat_of_prod_eq_one hprod h2 i).toKNStructure

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$((h^\flat)^{-1}, d_i \circ (h^\flat)^{-1}, (h^\flat)^{-1} \circ d_i)$ is a KN-structure for all
$i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isKNStructure_hFlatInv_comp_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsKNStructure (hFlatInv ε d) ((d i).toLinearMap ∘ₗ hFlatInv ε d)
      (hFlatInv ε d ∘ₗ (d i).toLinearMap) :=
  (h.isKDStructure_hFlatInv_of_prod_eq_one hprod h2 i).toKNStructure

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free,
$((h^\flat)^{-1}, S_i, N_i)$ is a KN-structure for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isKNStructure_hFlatInv_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    IsKNStructure (hFlatInv ε d) (dualNijOp d i) (nijOp d i) := by
  have hkn := h.isKNStructure_hFlatInv_comp_of_prod_eq_one hprod h2 i
  rw [h.comp_hFlatInv_eq i, h.hFlatInv_comp_eq_of_prod_eq_one hprod i] at hkn
  simpa only [smul_smul, h.eps_mul_self (i + 1), one_smul] using hkn.smul_nij (ε (i + 1))

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = 1$ and $V$ is $2$-torsion-free, $T_i$ and
$(h^\flat)^{-1}$ are compatible $\mathcal{O}$-operators for all $i \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.areCompatible_inv_hFlatInv_of_prod_eq_one (h : IsHyperRDO ε d)
    (hprod : ε 1 * ε 2 * ε 3 = 1) (h2 : IsSMulRegular V (2 : ℕ)) (i : ZMod 3) :
    AreCompatibleOOperators (d i).symm.toLinearMap (hFlatInv ε d) := by
  have hc := (h.isKNStructure_hFlatInv_of_prod_eq_one hprod h2 i).areCompatible_pow 1 0
  simp only [pow_one, pow_zero, Module.End.one_eq_id, LinearMap.id_comp] at hc
  have heq : nijOp d i ∘ₗ hFlatInv ε d = (ε (i + 1) * ε i) • (d i).symm.toLinearMap := by
    have hi := (h.inv_comp_dualNijOp_eq i).2
    rw [hprod, one_smul] at hi
    have hi' := congrArg (ε (i + 1) • ·) hi.symm
    rw [smul_smul, h.eps_mul_self (i + 1), one_smul] at hi'
    calc nijOp d i ∘ₗ hFlatInv ε d
        = nijOp d i ∘ₗ (ε (i + 1) • (nijOp d i ∘ₗ (d i).symm.toLinearMap)) := by rw [hi']
      _ = ε (i + 1) • ((nijOp d i ∘ₗ nijOp d i) ∘ₗ (d i).symm.toLinearMap) := by
          simp only [LinearMap.comp_smul, LinearMap.comp_assoc]
      _ = (ε (i + 1) * ε i) • (d i).symm.toLinearMap := by
          rw [h.nijOp_comp_self i, LinearMap.smul_comp, LinearMap.id_comp, smul_smul]
  rw [heq] at hc
  have hc' := hc.smul_left (ε (i + 1) * ε i)
  rwa [smul_smul, show (ε (i + 1) * ε i) * (ε (i + 1) * ε i) =
      (ε (i + 1) * ε (i + 1)) * (ε i * ε i) by ring, h.eps_mul_self (i + 1),
    h.eps_mul_self i, mul_one, one_smul] at hc'

end ProdOne

/-! ### 2. Strict Hyper and Para-Hyper Relative Differential Operators -/

section ParaDefs

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

variable (R) in
/-- Standard sign tuple `(1, 1, -1)` on `ZMod 3` (where `3 = 0` carries `-1`). -/
def stdParaEps : ZMod 3 → R := fun i ↦ if i = 0 then -1 else 1

/-- Definitional unfolding of `stdParaEps`. -/
theorem stdParaEps_def (i : ZMod 3) : stdParaEps R i = if i = 0 then -1 else 1 := rfl

/-- Pointwise evaluation of `stdParaEps`. -/
@[simp, grind =]
theorem stdParaEps_apply (i : ZMod 3) : stdParaEps R i = if i = 0 then -1 else 1 := rfl

/-- Value `stdParaEps R 1 = 1`. -/
theorem stdParaEps_one : stdParaEps R 1 = 1 := by
  have h : (1 : ZMod 3) ≠ 0 := by decide
  simp [h]

/-- Value `stdParaEps R 2 = 1`. -/
theorem stdParaEps_two : stdParaEps R 2 = 1 := by
  have h : (2 : ZMod 3) ≠ 0 := by decide
  simp [h]

/-- Value `stdParaEps R 3 = -1`. -/
theorem stdParaEps_three : stdParaEps R 3 = -1 := by
  have h : (3 : ZMod 3) = 0 := by decide
  simp [h]

/-- A triple $(d_1, d_2, d_3)$ is a *hyper relative differential operator* if it is an
$\varepsilon$-hyper relative differential operator with $\varepsilon = (-1, -1, -1)$. -/
def IsStrictHyperRDO (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) : Prop :=
  IsHyperRDO ε d ∧ ∀ i : ZMod 3, ε i = -1

/-- Definitional unfolding of `IsStrictHyperRDO`. -/
theorem isStrictHyperRDO_def (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) :
    IsStrictHyperRDO ε d = (IsHyperRDO ε d ∧ ∀ i : ZMod 3, ε i = -1) := rfl

/-- Pointwise characterization of `IsStrictHyperRDO`. -/
@[simp, grind =]
theorem isStrictHyperRDO_iff {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V} :
    IsStrictHyperRDO ε d ↔ IsHyperRDO ε d ∧ ∀ i : ZMod 3, ε i = -1 := Iff.rfl

/-- Projection from `IsStrictHyperRDO` to `IsHyperRDO`. -/
theorem IsStrictHyperRDO.isHyperRDO {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsStrictHyperRDO ε d) : IsHyperRDO ε d := h.1

/-- Every strict hyper RDO has $\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$. -/
theorem IsStrictHyperRDO.eps_prod_eq_neg_one {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsStrictHyperRDO ε d) : ε 1 * ε 2 * ε 3 = -1 := by
  rw [h.2 1, h.2 2, h.2 3]; ring

/-- A triple $(d_1, d_2, d_3)$ is a *para-hyper relative differential operator* if it is an
$\varepsilon$-hyper relative differential operator with $\varepsilon_1 \varepsilon_2 \varepsilon_3 =
-1$ and not all $\varepsilon_i$ equal to $-1$. -/
def IsParaHyperRDO (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) : Prop :=
  IsHyperRDO ε d ∧ ε 1 * ε 2 * ε 3 = -1 ∧ ¬ ∀ i : ZMod 3, ε i = -1

/-- Definitional unfolding of `IsParaHyperRDO`. -/
theorem isParaHyperRDO_def (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) :
    IsParaHyperRDO ε d =
      (IsHyperRDO ε d ∧ ε 1 * ε 2 * ε 3 = -1 ∧ ¬ ∀ i : ZMod 3, ε i = -1) := rfl

/-- Pointwise characterization of `IsParaHyperRDO`. -/
@[simp, grind =]
theorem isParaHyperRDO_iff {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V} :
    IsParaHyperRDO ε d ↔
      IsHyperRDO ε d ∧ ε 1 * ε 2 * ε 3 = -1 ∧ ¬ ∀ i : ZMod 3, ε i = -1 := Iff.rfl

/-- Projection from `IsParaHyperRDO` to `IsHyperRDO`. -/
theorem IsParaHyperRDO.isHyperRDO {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsParaHyperRDO ε d) : IsHyperRDO ε d := h.1

/-- Any para-hyper RDO automatically forces $(1 : R) \neq -1$. -/
theorem IsParaHyperRDO.one_ne_neg_one {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsParaHyperRDO ε d) : (1 : R) ≠ -1 := by
  intro h1
  apply h.2.2
  intro i
  rcases h.1.eps_cases i with hi | hi
  · exact hi.trans h1
  · exact hi

/-- Every para-hyper RDO has a unique index $k \in \mathbb{Z}_3$ with $\varepsilon_k = -1$ and
$\varepsilon_{k+1} = \varepsilon_{k-1} = 1$. -/
theorem IsParaHyperRDO.existsUnique_neg_one {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsParaHyperRDO ε d) :
    ∃! k : ZMod 3, ε k = -1 ∧ ε (k + 1) = 1 ∧ ε (k - 1) = 1 := by
  have h1 := h.one_ne_neg_one
  have hprod := h.2.1
  rcases h.1.eps_cases 0 with h0 | h0 <;> rcases h.1.eps_cases 1 with h1' | h1' <;>
    rcases h.1.eps_cases 2 with h2' | h2'
  · exfalso
    change ε 1 * ε 2 * ε 0 = -1 at hprod
    rw [h0, h1', h2', mul_one, mul_one] at hprod
    exact h1 hprod
  · refine ⟨2, ⟨h2', h0, h1'⟩, fun k hk ↦ ?_⟩
    fin_cases k
    · exact absurd (hk.1.symm.trans h0) h1.symm
    · exact absurd (hk.1.symm.trans h1') h1.symm
    · rfl
  · refine ⟨1, ⟨h1', h2', h0⟩, fun k hk ↦ ?_⟩
    fin_cases k
    · exact absurd (hk.1.symm.trans h0) h1.symm
    · rfl
    · exact absurd (hk.1.symm.trans h2') h1.symm
  · exfalso
    change ε 1 * ε 2 * ε 0 = -1 at hprod
    rw [h0, h1', h2'] at hprod
    exact h1 (by linear_combination hprod)
  · refine ⟨0, ⟨h0, h1', h2'⟩, fun k hk ↦ ?_⟩
    fin_cases k
    · rfl
    · exact absurd (hk.1.symm.trans h1') h1.symm
    · exact absurd (hk.1.symm.trans h2') h1.symm
  · exfalso
    change ε 1 * ε 2 * ε 0 = -1 at hprod
    rw [h0, h1', h2'] at hprod
    exact h1 (by linear_combination hprod)
  · exfalso
    change ε 1 * ε 2 * ε 0 = -1 at hprod
    rw [h0, h1', h2'] at hprod
    exact h1 (by linear_combination hprod)
  · exfalso
    apply h.2.2
    intro i; fin_cases i <;> assumption

private lemma zmod3_zero_one_two (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  exact h i

/-- Any para-hyper RDO admits a cyclic index shift `i ↦ d (i + k)` satisfying `stdParaEps R`
$= (1, 1, -1)$. -/
theorem IsParaHyperRDO.exists_cyclicShift_stdParaEps {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsParaHyperRDO ε d) :
    ∃ k : ZMod 3, IsParaHyperRDO (stdParaEps R) (fun i ↦ d (i + k)) := by
  obtain ⟨k, ⟨hk0, hk1, hk2⟩, _⟩ := h.existsUnique_neg_one
  have h0 : stdParaEps R 0 = -1 := by rw [stdParaEps_def]; simp
  refine ⟨k, ⟨fun i ↦ ?_, fun i ↦ h.1.isRelativeDiffOp (i + k), fun i ↦ ?_⟩, ?_, ?_⟩
  · rcases zmod3_zero_one_two i with rfl | rfl | rfl
    · right; exact h0
    · left; exact stdParaEps_one
    · left; exact stdParaEps_two
  · have hnij : nijOp (fun j ↦ d (j + k)) i = nijOp d (i + k) := by
      simp only [nijOp_def, show i - 1 + k = (i + k) - 1 by ring,
        show i + 1 + k = (i + k) + 1 by ring]
    rw [hnij, h.1.nijOp_comp_self (i + k)]
    rcases zmod3_zero_one_two i with rfl | rfl | rfl
    · rw [zero_add, hk0, h0]
    · rw [add_comm 1 k, hk1, stdParaEps_one]
    · have h2 : (2 : ZMod 3) = -1 := by decide
      rw [h2, add_comm (-1 : ZMod 3) k, ← sub_eq_add_neg, hk2, ← h2, stdParaEps_two]
  · rw [stdParaEps_one, stdParaEps_two, stdParaEps_three]; ring
  · intro hall
    exact h.one_ne_neg_one (by simpa [stdParaEps_one] using hall 1)

end ParaDefs

/-! ### 3. Theorem 4.8: Characterization via Complex and Para-Complex Structures -/

section Theorem48Helpers

private lemma linearEquiv_symm_comp_eq_of_comp {R L V : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {hEquiv : L ≃ₗ[R] V} {A B : Module.End R L} (d₀ : L ≃ₗ[R] V)
    (hd : d₀.toLinearMap = hEquiv.toLinearMap ∘ₗ A) (hAB : A ∘ₗ B = LinearMap.id) :
    d₀.symm.toLinearMap ∘ₗ hEquiv.toLinearMap = B := by
  ext x
  have hABx : A (B x) = x := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hAB x
  have hx := congrArg d₀.symm (LinearMap.congr_fun hd (B x))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    hABx] using hx.symm

private lemma comp_comp_eq_neg_id_of_anticomm {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] {I₁ I₂ : Module.End R L}
    (hI1 : I₁ ∘ₗ I₁ = -LinearMap.id) (hI2 : I₂ ∘ₗ I₂ = -LinearMap.id)
    (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁)) :
    (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id := by
  ext x
  have h1 : ∀ y, I₁ (I₁ y) = -y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hI1 y
  have h2 : ∀ y, I₂ (I₂ y) = -y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hI2 y
  have ha : ∀ y, I₁ (I₂ y) = -(I₂ (I₁ y)) := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
  rw [ha (I₁ (I₂ x)), h1 (I₂ x), map_neg, h2 x, neg_neg]

private lemma para_comp_comp_eq_neg_id_of_anticomm {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] {I₁ I₂ : Module.End R L}
    (hI1 : I₁ ∘ₗ I₁ = LinearMap.id) (hI2 : I₂ ∘ₗ I₂ = LinearMap.id)
    (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁)) :
    (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id := by
  ext x
  have h1 : ∀ y, I₁ (I₁ y) = y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hI1 y
  have h2 : ∀ y, I₂ (I₂ y) = y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hI2 y
  have ha : ∀ y, I₁ (I₂ y) = -(I₂ (I₁ y)) := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
  rw [ha (I₁ (I₂ x)), h1 (I₂ x), h2 x]

private lemma zmod3_three_ne_one : (3 : ZMod 3) ≠ 1 := by decide
private lemma zmod3_two_ne_three : (2 : ZMod 3) ≠ 3 := by decide
private lemma zmod3_two_ne_one : (2 : ZMod 3) ≠ 1 := by decide

end Theorem48Helpers

section Theorem48

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- A triple $(d_1, d_2, d_3)$ is a strict hyper relative differential operator
($\varepsilon = (-1, -1, -1)$) if and only if there exist an invertible linear map
$h^\flat : L \simeq_R V$ and anticommuting complex structures $I_1, I_2$ on $L$ such that
$d_i = h^\flat \circ I_i$ are relative differential operators for $i = 1, 2, 3$ with
$I_3 = I_1 \circ I_2$. -/
theorem isStrictHyperRDO_iff_exists_complex (d : ZMod 3 → L ≃ₗ[R] V) :
    IsStrictHyperRDO (fun _ : ZMod 3 ↦ (-1 : R)) d ↔
      ∃ (hEquiv : L ≃ₗ[R] V) (I₁ I₂ : Module.End R L),
        IsComplexOp I₁ ∧ IsComplexOp I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
          (d 1).toLinearMap = hEquiv.toLinearMap ∘ₗ I₁ ∧
          (d 2).toLinearMap = hEquiv.toLinearMap ∘ₗ I₂ ∧
          (d 3).toLinearMap = hEquiv.toLinearMap ∘ₗ (I₁ ∘ₗ I₂) ∧
          ∀ i : ZMod 3, IsRelativeDiffOp (d i).toLinearMap := by
  constructor
  · intro ⟨h, _⟩
    refine ⟨h.hFlatEquiv, nijOp d 1, nijOp d 2,
      h.isComplexOp_nijOp rfl, h.isComplexOp_nijOp rfl, ?_, ?_, ?_, ?_, h.isRelativeDiffOp⟩
    · have h12 := (h.nijOp_comp_nijOp_of_ne zmod3_two_ne_one.symm).1
      simpa only [neg_mul, one_mul, neg_neg, neg_one_smul] using h12
    · have hc := (h.hFlat_comp_nijOp_eq 1).1.trans (h.hFlat_comp_nijOp_eq 1).2
      simpa only [neg_mul, one_mul, neg_neg, one_smul, IsHyperRDO.toLinearMap_hFlatEquiv]
        using hc.symm
    · have hc := (h.hFlat_comp_nijOp_eq 2).1.trans (h.hFlat_comp_nijOp_eq 2).2
      simpa only [neg_mul, one_mul, neg_neg, one_smul, IsHyperRDO.toLinearMap_hFlatEquiv]
        using hc.symm
    · have h12 := (h.nijOp_comp_nijOp_of_ne zmod3_two_ne_one.symm).2
      rw [show (1 : ZMod 3) + 1 = 2 by decide] at h12
      simp only [↓reduceIte, neg_mul, one_mul, neg_neg, one_smul,
        show (1 : ZMod 3) - 1 = 3 by decide] at h12
      have hc := (h.hFlat_comp_nijOp_eq 3).1.trans (h.hFlat_comp_nijOp_eq 3).2
      simp only [neg_mul, one_mul, neg_neg, one_smul] at hc
      rw [h12, IsHyperRDO.toLinearMap_hFlatEquiv, hc]
  · rintro ⟨hEquiv, I₁, I₂, hI1, hI2, hanti, hd1, hd2, hd3, hdrdo⟩
    rw [isComplexOp_iff] at hI1 hI2
    have hI3sq : (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id :=
      comp_comp_eq_neg_id_of_anticomm hI1.1 hI2.1 hanti
    have hs1 : (d 1).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = -I₁ :=
      linearEquiv_symm_comp_eq_of_comp (d 1) hd1 (by simp [hI1.1])
    have hs2 : (d 2).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = -I₂ :=
      linearEquiv_symm_comp_eq_of_comp (d 2) hd2 (by simp [hI2.1])
    have hs3 : (d 3).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = -(I₁ ∘ₗ I₂) :=
      linearEquiv_symm_comp_eq_of_comp (d 3) hd3 (by simp [hI3sq])
    have hN1 : nijOp d 1 = I₁ := by
      rw [nijOp_def, show (1 : ZMod 3) - 1 = 3 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
        hd2, ← LinearMap.comp_assoc, hs3, LinearMap.neg_comp, LinearMap.comp_assoc, hI2.1,
        LinearMap.comp_neg, LinearMap.comp_id, neg_neg]
    have hN2 : nijOp d 2 = I₂ := by
      rw [nijOp_def, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
        hd3, ← LinearMap.comp_assoc, hs1, LinearMap.neg_comp, ← LinearMap.comp_assoc, hI1.1,
        LinearMap.neg_comp, LinearMap.id_comp, neg_neg]
    have hN3 : nijOp d 3 = I₁ ∘ₗ I₂ := by
      rw [nijOp_def, show (3 : ZMod 3) - 1 = 2 by decide, show (3 : ZMod 3) + 1 = 1 by decide,
        hd1, ← LinearMap.comp_assoc, hs2, LinearMap.neg_comp, ← hanti]
    refine ⟨⟨fun _ ↦ Or.inr rfl, hdrdo, fun i ↦ ?_⟩, fun _ ↦ rfl⟩
    fin_cases i
    · change nijOp d 3 ∘ₗ nijOp d 3 = (-1 : R) • LinearMap.id
      rw [hN3, hI3sq, neg_one_smul]
    · change nijOp d 1 ∘ₗ nijOp d 1 = (-1 : R) • LinearMap.id
      rw [hN1, hI1.1, neg_one_smul]
    · change nijOp d 2 ∘ₗ nijOp d 2 = (-1 : R) • LinearMap.id
      rw [hN2, hI2.1, neg_one_smul]

/-- Equivalent characterization of strict hyper relative differential operators using
`LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket R L)`. -/
theorem isStrictHyperRDO_iff_exists_isComplexLieStructure (d : ZMod 3 → L ≃ₗ[R] V) :
    IsStrictHyperRDO (fun _ : ZMod 3 ↦ (-1 : R)) d ↔
      ∃ (hEquiv : L ≃ₗ[R] V) (I₁ I₂ : Module.End R L),
        LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket R L) I₁ ∧
          LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket R L) I₂ ∧
          I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
          (d 1).toLinearMap = hEquiv.toLinearMap ∘ₗ I₁ ∧
          (d 2).toLinearMap = hEquiv.toLinearMap ∘ₗ I₂ ∧
          (d 3).toLinearMap = hEquiv.toLinearMap ∘ₗ (I₁ ∘ₗ I₂) ∧
          ∀ i : ZMod 3, IsRelativeDiffOp (d i).toLinearMap := by
  simp only [isStrictHyperRDO_iff_exists_complex, ← isComplexOp_iff_isComplexLieStructure]

/-- Assuming $(1 : R) \neq -1$, a triple $(d_1, d_2, d_3)$ is a para-hyper relative differential
operator with standard signs $(1, 1, -1)$ if and only if there exist an invertible linear map
$h^\flat : L \simeq_R V$ and anticommuting para-complex structures $I_1, I_2$ on $L$ such that
$d_i = h^\flat \circ I_i$ are relative differential operators for $i = 1, 2, 3$ with
$I_3 = I_1 \circ I_2$. -/
theorem isParaHyperRDO_std_iff_exists_paraComplex (h1 : (1 : R) ≠ -1)
    (d : ZMod 3 → L ≃ₗ[R] V) :
    IsParaHyperRDO (stdParaEps R) d ↔
      ∃ (hEquiv : L ≃ₗ[R] V) (I₁ I₂ : Module.End R L),
        IsParaComplexOp I₁ ∧ IsParaComplexOp I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
          (d 1).toLinearMap = hEquiv.toLinearMap ∘ₗ I₁ ∧
          (d 2).toLinearMap = hEquiv.toLinearMap ∘ₗ I₂ ∧
          (d 3).toLinearMap = hEquiv.toLinearMap ∘ₗ (I₁ ∘ₗ I₂) ∧
          ∀ i : ZMod 3, IsRelativeDiffOp (d i).toLinearMap := by
  constructor
  · intro h
    refine ⟨h.1.hFlatEquiv, -nijOp d 1, nijOp d 2,
      (h.1.isParaComplexOp_nijOp stdParaEps_one).neg,
      h.1.isParaComplexOp_nijOp stdParaEps_two, ?_, ?_, ?_, ?_, h.1.isRelativeDiffOp⟩
    · have h12 := (h.1.nijOp_comp_nijOp_of_ne zmod3_two_ne_one.symm).1
      rw [h.2.1, neg_one_smul] at h12
      rw [LinearMap.neg_comp, h12, LinearMap.comp_neg, neg_neg]
    · have hc := (h.1.hFlat_comp_nijOp_eq 1).1.trans (h.1.hFlat_comp_nijOp_eq 1).2
      rw [show (1 : ZMod 3) - 1 = 3 by decide, stdParaEps_one, stdParaEps_three,
        mul_neg_one, neg_one_smul] at hc
      have hc' := congrArg (-·) hc.symm
      rw [neg_neg, ← LinearMap.comp_neg] at hc'
      simpa only [IsHyperRDO.toLinearMap_hFlatEquiv] using hc'
    · have hc := (h.1.hFlat_comp_nijOp_eq 2).1.trans (h.1.hFlat_comp_nijOp_eq 2).2
      rw [show (2 : ZMod 3) - 1 = 1 by decide, stdParaEps_two, stdParaEps_one,
        mul_one, one_smul] at hc
      simpa only [IsHyperRDO.toLinearMap_hFlatEquiv] using hc.symm
    · have h12 := (h.1.nijOp_comp_nijOp_of_ne zmod3_two_ne_one.symm).2
      rw [show (1 : ZMod 3) + 1 = 2 by decide] at h12
      simp only [↓reduceIte, stdParaEps_one, stdParaEps_two, mul_one, one_smul,
        show (1 : ZMod 3) - 1 = 3 by decide] at h12
      have hc := (h.1.hFlat_comp_nijOp_eq 3).1.trans (h.1.hFlat_comp_nijOp_eq 3).2
      rw [show (3 : ZMod 3) - 1 = 2 by decide, stdParaEps_three, stdParaEps_two,
        neg_one_mul, neg_one_smul] at hc
      have hc' := congrArg (-·) hc.symm
      rw [neg_neg, ← LinearMap.comp_neg, ← h12, ← LinearMap.neg_comp] at hc'
      simpa only [IsHyperRDO.toLinearMap_hFlatEquiv] using hc'
  · rintro ⟨hEquiv, I₁, I₂, hI1, hI2, hanti, hd1, hd2, hd3, hdrdo⟩
    rw [isParaComplexOp_iff] at hI1 hI2
    have hI3sq : (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id :=
      para_comp_comp_eq_neg_id_of_anticomm hI1.1 hI2.1 hanti
    have hs1 : (d 1).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = I₁ :=
      linearEquiv_symm_comp_eq_of_comp (d 1) hd1 hI1.1
    have hs2 : (d 2).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = I₂ :=
      linearEquiv_symm_comp_eq_of_comp (d 2) hd2 hI2.1
    have hs3 : (d 3).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = -(I₁ ∘ₗ I₂) :=
      linearEquiv_symm_comp_eq_of_comp (d 3) hd3 (by simp [hI3sq])
    have hN1 : nijOp d 1 = -I₁ := by
      rw [nijOp_def, show (1 : ZMod 3) - 1 = 3 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
        hd2, ← LinearMap.comp_assoc, hs3, LinearMap.neg_comp, LinearMap.comp_assoc, hI2.1,
        LinearMap.comp_id]
    have hN2 : nijOp d 2 = I₂ := by
      rw [nijOp_def, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
        hd3, ← LinearMap.comp_assoc, hs1, ← LinearMap.comp_assoc, hI1.1, LinearMap.id_comp]
    have hN3 : nijOp d 3 = -(I₁ ∘ₗ I₂) := by
      rw [nijOp_def, show (3 : ZMod 3) - 1 = 2 by decide, show (3 : ZMod 3) + 1 = 1 by decide,
        hd1, ← LinearMap.comp_assoc, hs2, ← neg_eq_iff_eq_neg.mpr hanti]
    refine ⟨⟨fun i ↦ ?_, hdrdo, fun i ↦ ?_⟩, ?_, ?_⟩
    · fin_cases i
      · right; exact stdParaEps_three
      · left; exact stdParaEps_one
      · left; exact stdParaEps_two
    · fin_cases i
      · change nijOp d 3 ∘ₗ nijOp d 3 = stdParaEps R 3 • LinearMap.id
        rw [hN3, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, hI3sq, stdParaEps_three,
          neg_one_smul]
      · change nijOp d 1 ∘ₗ nijOp d 1 = stdParaEps R 1 • LinearMap.id
        rw [hN1, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, hI1.1, stdParaEps_one, one_smul]
      · change nijOp d 2 ∘ₗ nijOp d 2 = stdParaEps R 2 • LinearMap.id
        rw [hN2, hI2.1, stdParaEps_two, one_smul]
    · rw [stdParaEps_one, stdParaEps_two, stdParaEps_three]; ring
    · intro hall
      exact h1 (by simpa [stdParaEps_one] using hall 1)

/-- Every standard para-hyper relative differential operator induces complex-product Lie structures
`(-N₃, -N₁)` and `(-N₃, N₂)` in the sense of `LinearMap.IsComplexProductLieStructure`. -/
theorem IsParaHyperRDO.isComplexProductLieStructure_std {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsParaHyperRDO (stdParaEps R) d) :
    LinearMap.IsComplexProductLieStructure (LieAlgebra.lieBracket R L)
        (-nijOp d 3) (-nijOp d 1) ∧
      LinearMap.IsComplexProductLieStructure (LieAlgebra.lieBracket R L)
        (-nijOp d 3) (nijOp d 2) := by
  have hN3c : IsComplexOp (-nijOp d 3) := (h.1.isComplexOp_nijOp stdParaEps_three).neg
  have hN3 := (isComplexOp_iff_isComplexLieStructure (-nijOp d 3)).mp hN3c
  have hN1 := (h.1.isParaComplexOp_nijOp stdParaEps_one).neg
  have hN2 := h.1.isParaComplexOp_nijOp stdParaEps_two
  have hN1sq : (-nijOp d 1) ∘ₗ (-nijOp d 1) = LinearMap.id := (isParaComplexOp_iff.mp hN1).1
  have hN1t : LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket R L) (-nijOp d 1) = 0 := by
    rw [← isNijenhuisOp_def]
    exact (isParaComplexOp_iff.mp hN1).2
  have hN2sq : nijOp d 2 ∘ₗ nijOp d 2 = LinearMap.id := (isParaComplexOp_iff.mp hN2).1
  have hN2t : LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket R L) (nijOp d 2) = 0 := by
    rw [← isNijenhuisOp_def]
    exact (isParaComplexOp_iff.mp hN2).2
  have hanti13 : (-nijOp d 1) ∘ₗ (-nijOp d 3) = -((-nijOp d 3) ∘ₗ (-nijOp d 1)) := by
    have h13 := (h.1.nijOp_comp_nijOp_of_ne zmod3_three_ne_one.symm).1
    rw [h.2.1, neg_one_smul] at h13
    simpa only [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg] using h13
  have hanti23 : nijOp d 2 ∘ₗ (-nijOp d 3) = -((-nijOp d 3) ∘ₗ nijOp d 2) := by
    have h23 := (h.1.nijOp_comp_nijOp_of_ne zmod3_two_ne_three).1
    rw [h.2.1, neg_one_smul] at h23
    simp only [LinearMap.comp_neg, LinearMap.neg_comp, h23, neg_neg]
  exact ⟨LinearMap.isComplexProductLieStructure_of_anticomm hN3 hN1sq hN1t hanti13,
    LinearMap.isComplexProductLieStructure_of_anticomm hN3 hN2sq hN2t hanti23⟩

/-- Equivalent characterization of standard para-hyper RDOs using
`LinearMap.IsParaComplexLieStructure (LieAlgebra.lieBracket R L)`. -/
theorem isParaHyperRDO_std_iff_exists_isParaComplexLieStructure (h1 : (1 : R) ≠ -1)
    (d : ZMod 3 → L ≃ₗ[R] V) :
    IsParaHyperRDO (stdParaEps R) d ↔
      ∃ (hEquiv : L ≃ₗ[R] V) (I₁ I₂ : Module.End R L),
        LinearMap.IsParaComplexLieStructure (LieAlgebra.lieBracket R L) I₁ ∧
          LinearMap.IsParaComplexLieStructure (LieAlgebra.lieBracket R L) I₂ ∧
          I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
          (d 1).toLinearMap = hEquiv.toLinearMap ∘ₗ I₁ ∧
          (d 2).toLinearMap = hEquiv.toLinearMap ∘ₗ I₂ ∧
          (d 3).toLinearMap = hEquiv.toLinearMap ∘ₗ (I₁ ∘ₗ I₂) ∧
          ∀ i : ZMod 3, IsRelativeDiffOp (d i).toLinearMap := by
  constructor
  · intro h
    have hcp := h.isComplexProductLieStructure_std
    have hN12 : (-nijOp d 1) ∘ₗ nijOp d 2 = -(nijOp d 2 ∘ₗ (-nijOp d 1)) := by
      have h12 := (h.1.nijOp_comp_nijOp_of_ne zmod3_two_ne_one.symm).1
      rw [h.2.1, neg_one_smul] at h12
      rw [LinearMap.neg_comp, h12, LinearMap.comp_neg, neg_neg]
    have hc1 := (h.1.hFlat_comp_nijOp_eq 1).1.trans (h.1.hFlat_comp_nijOp_eq 1).2
    rw [show (1 : ZMod 3) - 1 = 3 by decide, stdParaEps_one, stdParaEps_three,
      mul_neg_one, neg_one_smul] at hc1
    have hc1' := congrArg (-·) hc1.symm
    rw [neg_neg, ← LinearMap.comp_neg] at hc1'
    have hc2 := (h.1.hFlat_comp_nijOp_eq 2).1.trans (h.1.hFlat_comp_nijOp_eq 2).2
    rw [show (2 : ZMod 3) - 1 = 1 by decide, stdParaEps_two, stdParaEps_one,
      mul_one, one_smul] at hc2
    have h12 := (h.1.nijOp_comp_nijOp_of_ne zmod3_two_ne_one.symm).2
    rw [show (1 : ZMod 3) + 1 = 2 by decide] at h12
    simp only [↓reduceIte, stdParaEps_one, stdParaEps_two, mul_one, one_smul,
      show (1 : ZMod 3) - 1 = 3 by decide] at h12
    have hc3 := (h.1.hFlat_comp_nijOp_eq 3).1.trans (h.1.hFlat_comp_nijOp_eq 3).2
    rw [show (3 : ZMod 3) - 1 = 2 by decide, stdParaEps_three, stdParaEps_two,
      neg_one_mul, neg_one_smul] at hc3
    have hc3' := congrArg (-·) hc3.symm
    rw [neg_neg, ← LinearMap.comp_neg, ← h12, ← LinearMap.neg_comp] at hc3'
    exact ⟨h.1.hFlatEquiv, -nijOp d 1, nijOp d 2, hcp.1.2.1, hcp.2.2.1, hN12,
      by simpa only [IsHyperRDO.toLinearMap_hFlatEquiv] using hc1',
      by simpa only [IsHyperRDO.toLinearMap_hFlatEquiv] using hc2.symm,
      by simpa only [IsHyperRDO.toLinearMap_hFlatEquiv] using hc3',
      h.1.isRelativeDiffOp⟩
  · rintro ⟨hEquiv, I₁, I₂, hI1, hI2, hanti, hd1, hd2, hd3, hdrdo⟩
    rw [isParaHyperRDO_std_iff_exists_paraComplex h1]
    refine ⟨hEquiv, I₁, I₂, ?_, ?_, hanti, hd1, hd2, hd3, hdrdo⟩
    · exact isParaComplexOp_iff.mpr ⟨hI1.1, by rw [isNijenhuisOp_def]; exact hI1.2.1⟩
    · exact isParaComplexOp_iff.mpr ⟨hI2.1, by rw [isNijenhuisOp_def]; exact hI2.2.1⟩

end Theorem48

end Papers.arxiv_2604_18927
