module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhua Zheng, Yang Xu, Yidan Chen, Haibin
   Kan, Guangyue Han, "Generalized Rank Weight and Extended Generalized Poset Weight Defined For
   Codes Over Rings: A Galois Connection Approach", arXiv:2607.02377 (v1),
   https://arxiv.org/abs/2607.02377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2607_02377.CodingExamples
public import Papers.arxiv_2607_02377.RankWeightPIR
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Associated Delsarte Codes, Evasive Subspaces, and the Scattered Bound (`arXiv:2607.02377v1`)

Formalization of Example 3.2 in Subsection 3.2, the theory of $(h, r)$-evasive subspaces and
Remark 3.1 in Subsection 3.11, the field-specialization bridges of Remarks 4.1, 4.2, and
4.3(1)--(2) in Subsection 4.1, and the scattered bound for $(h, h)$-evasive subspaces in
Remark 4.7 of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, and Guangyue Han, *Generalized Rank
Weight and Extended Generalized Poset Weight Defined For Codes Over Rings: A Galois Connection
Approach* (`arXiv:2607.02377v1`), proved under standard Lean axioms.

## Main declarations

- **Associated Delsarte codes of Gabidulin codes**: `gabidulinToMatrix`,
  `sum_gabidulinToMatrix_smul`, `associatedDelsarteCode`, `finrank_associatedDelsarteCode`,
  `isIntGaloisConnection_associatedDelsarteCode`, `delsarteDRP_associatedDelsarteCode`,
  `delsarteGMW_associatedDelsarteCode`.
- **$(h, r)$-evasive subspaces and Gabidulin generalized rank weights**: `IsEvasiveSubspace`,
  `genMatrixCode`, `rowSpanSubspace`, `finrank_rowSpanSubspace_eq`,
  `isEvasiveSubspace_rowSpanSubspace_iff_le_gabidulinGRW`,
  `le_gabidulinGRW_iff_le_euclideanDual`, `isEvasiveSubspace_rowSpanSubspace_tfae`,
  `gabidulinGRW_le_and_isEvasiveSubspace_self_iff`, `isEvasiveSubspace_self_iff_eq`,
  `le_and_isEvasiveSubspace_sub`.
- **Field rank-metric bridges and the scattered bound**: `colVecToMatrix`,
  `rankSupportElem_eq_matrixColSpace`, `rankSupport_eq_matrixColSupport`,
  `genRankWeight_eq_delsarteGMW`, `rankProfile_eq_delsarteDRP`, `isMRDCode_iff_delsarteGMW`,
  `isQMRDCode_iff_delsarteGMW`, `isNMRDCode_iff_delsarteGMW`, `isIMRDCode_iff_delsarteGMW`,
  `isEvasiveRankCode_iff_delsarteGMW`, `delsarteGMW_associatedDelsarteCode_evasive_index`,
  `isEvasiveSubspace_iff_isEvasiveRankCode_associated`, `scattered_bound_rankCode_field`,
  `scattered_bound_evasive_subspace`, `scattered_bound_evasive_subspace_finrank`,
  `exists_maximum_scattered_subspace_witness`.

## Source correspondence

- Subsection 3.2, Example 3.2: `gabidulinToMatrix`, `sum_gabidulinToMatrix_smul`,
  `associatedDelsarteCode`, `finrank_associatedDelsarteCode`,
  `isIntGaloisConnection_associatedDelsarteCode`, `delsarteDRP_associatedDelsarteCode`,
  `delsarteGMW_associatedDelsarteCode`.
- Subsection 3.11, preamble and `[25, Theorem 3.3]`: `IsEvasiveSubspace`, `genMatrixCode`,
  `rowSpanSubspace`, `finrank_rowSpanSubspace_eq`,
  `isEvasiveSubspace_rowSpanSubspace_iff_le_gabidulinGRW`,
  `le_gabidulinGRW_iff_le_euclideanDual`, `isEvasiveSubspace_rowSpanSubspace_tfae`.
- Subsection 3.11, Remark 3.1: `gabidulinGRW_le_and_isEvasiveSubspace_self_iff`,
  `isEvasiveSubspace_self_iff_eq`, `le_and_isEvasiveSubspace_sub`.
- Subsection 4.1, Remark 4.1: `colVecToMatrix`, `rankSupportElem_eq_matrixColSpace`,
  `rankSupport_eq_matrixColSupport`.
- Subsection 4.1, Remark 4.2: `genRankWeight_eq_delsarteGMW`, `rankProfile_eq_delsarteDRP`.
- Subsection 4.1, Remark 4.3(1)--(2): `isMRDCode_iff_delsarteGMW`, `isQMRDCode_iff_delsarteGMW`,
  `isNMRDCode_iff_delsarteGMW`, `isIMRDCode_iff_delsarteGMW`, `isEvasiveRankCode_iff_delsarteGMW`,
  `delsarteGMW_associatedDelsarteCode_evasive_index`,
  `isEvasiveSubspace_iff_isEvasiveRankCode_associated`.
- Subsection 4.7, Remark 4.7: `scattered_bound_rankCode_field`,
  `scattered_bound_evasive_subspace`, `scattered_bound_evasive_subspace_finrank`, and sharpness
  witness `exists_maximum_scattered_subspace_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02377

open scoped Matrix

/-! ### Associated Delsarte codes of Gabidulin codes -/

section AssociatedDelsarteCode

/-- Matrix representation $\mathcal{M}_b : E^{\iota} \simeq_F \mathrm{Mat}_{\iota, \nu}(F)$ with
respect to an ordered $F$-basis $b$ of $E$, sending $\alpha$ to the matrix of $b$-coordinates of
its entries $\alpha_i = \sum_{j \in \nu} \mathcal{M}_b(\alpha)_{i, j} b_j$. -/
noncomputable def gabidulinToMatrix {F E ι ν : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ν] (b : Module.Basis ν F E) : (ι → E) ≃ₗ[F] Matrix ι ν F :=
  LinearEquiv.piCongrRight fun _ : ι ↦ b.equivFun

theorem gabidulinToMatrix_def {F E ι ν : Type*} [Field F] [Field E] [Algebra F E] [Fintype ν]
    (b : Module.Basis ν F E) :
    (gabidulinToMatrix b : (ι → E) → Matrix ι ν F) = fun α i j ↦ b.repr (α i) j := by rfl

@[simp, grind =] theorem gabidulinToMatrix_apply {F E ι ν : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ν] (b : Module.Basis ν F E) (α : ι → E) (i : ι) (j : ν) :
    gabidulinToMatrix b α i j = b.repr (α i) j := by rfl

@[simp, grind =] theorem gabidulinToMatrix_symm_apply {F E ι ν : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ν] (b : Module.Basis ν F E) (M : Matrix ι ν F) (i : ι) :
    (gabidulinToMatrix b).symm M i = ∑ j : ν, M i j • b j :=
  b.equivFun_symm_apply (M i)

/-- Basis expansion identity $\sum_{j \in \nu} \mathcal{M}_b(\alpha)_{i, j} b_j = \alpha_i$ for
every $\alpha \in E^{\iota}$ and $i \in \iota$. -/
theorem sum_gabidulinToMatrix_smul {F E ι ν : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ν] (b : Module.Basis ν F E) (α : ι → E) (i : ι) :
    ∑ j : ν, gabidulinToMatrix b α i j • b j = α i :=
  b.sum_repr (α i)

/-- The Delsarte matrix code $Q = \{\mathcal{M}_b(\alpha) \mid \alpha \in C\} \le_F
\mathrm{Mat}_{\iota, \nu}(F)$ associated to an $E$-linear Gabidulin code $C \le_E E^{\iota}$ with
respect to an ordered $F$-basis $b$ of $E$. -/
noncomputable def associatedDelsarteCode {F E ι ν : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ν] (b : Module.Basis ν F E) (C : Submodule E (ι → E)) : Submodule F (Matrix ι ν F) :=
  (C.restrictScalars F).map (gabidulinToMatrix b).toLinearMap

theorem associatedDelsarteCode_def {F E ι ν : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ν] (b : Module.Basis ν F E) (C : Submodule E (ι → E)) :
    associatedDelsarteCode b C = (C.restrictScalars F).map (gabidulinToMatrix b).toLinearMap :=
  by rfl

@[simp, grind =] theorem mem_associatedDelsarteCode {F E ι ν : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ν] {b : Module.Basis ν F E} {C : Submodule E (ι → E)}
    {M : Matrix ι ν F} :
    M ∈ associatedDelsarteCode b C ↔ (gabidulinToMatrix b).symm M ∈ C := by
  rw [associatedDelsarteCode_def, Submodule.mem_map]
  refine ⟨?_, fun hM ↦
    ⟨(gabidulinToMatrix b).symm M, hM, (gabidulinToMatrix b).apply_symm_apply M⟩⟩
  rintro ⟨α, hα, rfl⟩
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact hα

theorem gabidulinToMatrix_mem_associatedDelsarteCode {F E ι ν : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ν] (b : Module.Basis ν F E) (C : Submodule E (ι → E)) (α : ι → E) :
    gabidulinToMatrix b α ∈ associatedDelsarteCode b C ↔ α ∈ C := by simp

private lemma card_basis_pos {F E ν : Type*} [Field F] [Field E] [Algebra F E] [Fintype ν]
    (b : Module.Basis ν F E) : 0 < Fintype.card ν := by
  have : Nonempty ν := by
    by_contra h
    have : IsEmpty ν := not_nonempty_iff.mp h
    have h1 := b.sum_repr (1 : E)
    simp at h1
  exact Fintype.card_pos

private lemma finrank_restrictScalars_eq_mul {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] (C : Submodule E V) :
    Module.finrank F (C.restrictScalars F) = Module.finrank F E * Module.finrank E C := by
  let e : ↥C ≃ₗ[F] ↥(C.restrictScalars F) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq, ← Module.finrank_mul_finrank F E ↥C]

/-- The $F$-dimension of the Delsarte code associated to $C \le_E E^{\iota}$ with respect to
$b : \mathrm{Basis}\,\nu\,F\,E$ equals $|\nu| \cdot \dim_E(C)$. -/
theorem finrank_associatedDelsarteCode {F E ι ν : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] [Fintype ν] (b : Module.Basis ν F E) (C : Submodule E (ι → E)) :
    Module.finrank F (associatedDelsarteCode b C) = Fintype.card ν * Module.finrank E C := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  rw [associatedDelsarteCode_def, LinearEquiv.finrank_map_eq,
    finrank_restrictScalars_eq_mul C, Module.finrank_eq_card_basis b]

/-- Under `gabidulinToMatrix b`, the $E/F$-closed subspace generated by $W \le_F F^{\iota}$ maps
onto the Delsarte column-space submodule $\delta(W) \le_F \mathrm{Mat}_{\iota, \nu}(F)$. -/
theorem associatedDelsarteCode_extClosedOrderIso {F E ι ν : Type*} [Field F] [Field E]
    [Algebra F E] [Finite ι] [Fintype ν] (b : Module.Basis ν F E) (W : Submodule F (ι → F)) :
    associatedDelsarteCode b (extClosedOrderIso (E := E) F ι W).1 = matrixDelta (ν := ν) W := by
  ext M
  rw [mem_associatedDelsarteCode, mem_extClosedOrderIso_iff b W, mem_matrixDelta,
    matrixColSpace_le_iff]
  have hrepr : ∀ (i : ι) (j : ν), b.repr ((gabidulinToMatrix b).symm M i) j = M i j :=
    fun i j ↦ by
      change gabidulinToMatrix b ((gabidulinToMatrix b).symm M) i j = M i j
      rw [(gabidulinToMatrix b).apply_symm_apply]
  simp only [hrepr]

private lemma associatedDelsarteCode_inf_matrixDelta {F E ι ν : Type*} [Field F] [Field E]
    [Algebra F E] [Finite ι] [Fintype ν] (b : Module.Basis ν F E) (C : Submodule E (ι → E))
    (W : Submodule F (ι → F)) :
    associatedDelsarteCode b C ⊓ matrixDelta (ν := ν) W =
      associatedDelsarteCode b (C ⊓ (extClosedOrderIso (E := E) F ι W).1) := by
  rw [← associatedDelsarteCode_extClosedOrderIso b W, associatedDelsarteCode_def,
    associatedDelsarteCode_def, associatedDelsarteCode_def,
    ← Submodule.map_inf _ (gabidulinToMatrix b).injective]
  rfl

/-- Both $(\mathbf{d}^G(C), \mathbf{K}^G(C))$ on $[0, \dim_E(C)] \times [0, |\iota|]$ and
$(\mathbf{d}^M(Q), \mathbf{K}^M(Q))$ on $[0, |\nu| \dim_E(C)] \times [0, |\iota|]$ form integer
Galois connections for $Q = \mathrm{associatedDelsarteCode}\,b\,C$. -/
theorem isIntGaloisConnection_associatedDelsarteCode {F E ι ν : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] [Fintype ν] (b : Module.Basis ν F E) (C : Submodule E (ι → E)) :
    IsIntGaloisConnection (Set.Icc 0 (Module.finrank E C : ℤ)) (Set.Icc 0 (Fintype.card ι : ℤ))
        (gabidulinGRW F C) (gabidulinDIP F C) ∧
      IsIntGaloisConnection (Set.Icc 0 ((Fintype.card ν : ℤ) * (Module.finrank E C : ℤ)))
        (Set.Icc 0 (Fintype.card ι : ℤ)) (delsarteGMW (associatedDelsarteCode b C))
        (delsarteDRP (associatedDelsarteCode b C)) := by
  refine ⟨isIntGaloisConnection_gabidulin F C, ?_⟩
  have hdim : (Module.finrank F (associatedDelsarteCode b C) : ℤ) =
      (Fintype.card ν : ℤ) * (Module.finrank E C : ℤ) := by
    exact_mod_cast finrank_associatedDelsarteCode b C
  exact hdim ▸ isIntGaloisConnection_delsarte (associatedDelsarteCode b C)

/-- Profile scaling formula $\mathbf{K}_l^M(Q) = |\nu| \cdot \mathbf{K}_l^G(C)$ for all
$l \in [0, |\iota|]$, where $Q$ is the Delsarte code associated to $C$ with respect to $b$. -/
theorem delsarteDRP_associatedDelsarteCode {F E ι ν : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [Fintype ν] (b : Module.Basis ν F E) (C : Submodule E (ι → E)) {l : ℤ}
    (hl : l ∈ Set.Icc 0 (Fintype.card ι : ℤ)) :
    delsarteDRP (associatedDelsarteCode b C) l =
      (Fintype.card ν : ℤ) * gabidulinDIP F C l := by
  set Q := associatedDelsarteCode b C
  set S_M : Set ℤ := {(Module.finrank F ↥(Q ⊓ matrixDelta (ν := ν) W) : ℤ) |
    (W : Submodule F (ι → F)) (_ : (Module.finrank F W : ℤ) = l)}
  set S_G : Set ℤ := {(Module.finrank E ↥(C ⊓ V) : ℤ) |
    (V : Submodule E (ι → E)) (_ : IsExtClosedSubspace F V) (_ : (Module.finrank E V : ℤ) = l)}
  have hS_eq : S_M = (fun x : ℤ ↦ (Fintype.card ν : ℤ) * x) '' S_G := by
    ext y
    simp only [S_M, S_G, Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨W, hWl, rfl⟩
      refine ⟨(Module.finrank E ↥(C ⊓ (extClosedOrderIso F ι W).1) : ℤ),
        ⟨(extClosedOrderIso F ι W).1, (extClosedOrderIso F ι W).2,
          by rw [finrank_extClosedOrderIso]; exact hWl, rfl⟩, ?_⟩
      rw [associatedDelsarteCode_inf_matrixDelta b C W, finrank_associatedDelsarteCode,
        Nat.cast_mul]
    · rintro ⟨_, ⟨V, hV, hVl, rfl⟩, rfl⟩
      let W := (extClosedOrderIso F ι).symm ⟨V, hV⟩
      have hVW : (extClosedOrderIso F ι W).1 = V := by simp [W]
      refine ⟨W, by rw [← finrank_extClosedOrderIso (E := E) F ι W, hVW]; exact hVl, ?_⟩
      rw [associatedDelsarteCode_inf_matrixDelta b C W, hVW, finrank_associatedDelsarteCode,
        Nat.cast_mul]
  obtain ⟨l_nat, rfl⟩ := Int.eq_ofNat_of_zero_le hl.1
  have hl_nat : l_nat ≤ Module.finrank F (ι → F) := by
    rw [Module.finrank_fintype_fun_eq_card]; exact Int.ofNat_le.mp hl.2
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := ι → F) hl_nat
  let W₀ : Submodule F (ι → F) := Submodule.span F (Set.range f)
  have hSG_ne : S_G.Nonempty := ⟨_, (extClosedOrderIso F ι W₀).1, (extClosedOrderIso F ι W₀).2,
    by rw [finrank_extClosedOrderIso, finrank_span_eq_card hf, Fintype.card_fin], rfl⟩
  have hSG_bdd : BddAbove S_G := ⟨(Module.finrank E C : ℤ), by
    rintro _ ⟨V, -, -, rfl⟩; exact_mod_cast Submodule.finrank_mono (inf_le_left : C ⊓ V ≤ C)⟩
  have hSM_bdd : BddAbove S_M := ⟨(Module.finrank F Q : ℤ), by
    rintro _ ⟨W, -, rfl⟩; exact_mod_cast Submodule.finrank_mono (inf_le_left : Q ⊓ _ ≤ Q)⟩
  rw [delsarteDRP_apply, gabidulinDIP_apply]
  change sSup S_M = (Fintype.card ν : ℤ) * sSup S_G
  refine le_antisymm (csSup_le (hS_eq ▸ hSG_ne.image _) ?_) (le_csSup hSM_bdd ?_)
  · rw [hS_eq]; rintro _ ⟨x, hx, rfl⟩
    exact Int.mul_le_mul_of_nonneg_left (le_csSup hSG_bdd hx) (Nat.cast_nonneg _)
  · rw [hS_eq]; exact ⟨sSup S_G, Int.csSup_mem hSG_ne hSG_bdd, rfl⟩

/-- Generalized matrix weight formula
$\mathbf{d}_a^M(Q) = \mathbf{d}_{\lceil a / |\nu| \rceil}^G(C)$ for all
$a \in [0, |\nu| \dim_E(C)]$, derived from `delsarteDRP_associatedDelsarteCode` and the scaling
uniqueness theorem for integer Galois connections. -/
theorem delsarteGMW_associatedDelsarteCode {F E ι ν : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] [Fintype ν] (b : Module.Basis ν F E) (C : Submodule E (ι → E)) {a : ℤ}
    (ha : a ∈ Set.Icc 0 ((Fintype.card ν : ℤ) * (Module.finrank E C : ℤ))) :
    delsarteGMW (associatedDelsarteCode b C) a =
      gabidulinGRW F C ⌈(a : ℚ) / (Fintype.card ν : ℚ)⌉ := by
  cases nonempty_fintype ι
  have hν_pos : (0 : ℤ) < (Fintype.card ν : ℤ) := Nat.cast_pos.mpr (card_basis_pos b)
  obtain ⟨hgcG, hgcM⟩ := isIntGaloisConnection_associatedDelsarteCode b C
  have hgcM' : IsIntGaloisConnection
      (Set.Icc 0 ((Fintype.card ν : ℤ) * (Module.finrank E C : ℤ)))
      (Set.Icc 0 (Fintype.card ι : ℤ)) (delsarteGMW (associatedDelsarteCode b C))
      (fun l ↦ (Fintype.card ν : ℤ) * gabidulinDIP F C l) := by
    rw [isIntGaloisConnection_iff]
    refine ⟨hgcM.mapsTo_left, fun l hl ↦ ?_, fun x hx l hl ↦ ?_⟩
    · dsimp only; rw [← delsarteDRP_associatedDelsarteCode b C hl]; exact hgcM.mapsTo_right hl
    · rw [← delsarteDRP_associatedDelsarteCode b C hl]; exact hgcM.le_iff_le hx hl
  exact eqOn_ceil_div_of_isIntGaloisConnection_mul hν_pos hgcG hgcM' a ha

end AssociatedDelsarteCode

/-! ### $(h, r)$-evasive subspaces and Gabidulin generalized rank weights -/

section EvasiveSubspaces

/-- An $F$-subspace $U \le_F E^{\kappa}$ is $(h, r)$-evasive in $E^{\kappa}$ if
$\dim_F(U \cap W) \le r$ for every $E$-subspace $W \le_E E^{\kappa}$ of $E$-dimension $h$. -/
def IsEvasiveSubspace (F : Type*) {E κ : Type*} [Field F] [Field E] [Algebra F E]
    (U : Submodule F (κ → E)) (h r : ℤ) : Prop :=
  ∀ W : Submodule E (κ → E), (Module.finrank E W : ℤ) = h →
    (Module.finrank F ↥(U ⊓ W.restrictScalars F) : ℤ) ≤ r

theorem isEvasiveSubspace_def (F : Type*) {E κ : Type*} [Field F] [Field E] [Algebra F E]
    (U : Submodule F (κ → E)) (h r : ℤ) :
    IsEvasiveSubspace F U h r =
      (∀ W : Submodule E (κ → E), (Module.finrank E W : ℤ) = h →
        (Module.finrank F ↥(U ⊓ W.restrictScalars F) : ℤ) ≤ r) := by rfl

@[simp, grind =] theorem isEvasiveSubspace_iff {F E κ : Type*} [Field F] [Field E] [Algebra F E]
    {U : Submodule F (κ → E)} {h r : ℤ} :
    IsEvasiveSubspace F U h r ↔
      ∀ W : Submodule E (κ → E), (Module.finrank E W : ℤ) = h →
        (Module.finrank F ↥(U ⊓ W.restrictScalars F) : ℤ) ≤ r := Iff.rfl

/-- The $E$-linear Gabidulin code $\{L \gamma^T \mid \gamma \in E^{\kappa}\} \le_E E^{\iota}$
generated by a matrix $L \in \mathrm{Mat}_{\iota, \kappa}(E)$. -/
def genMatrixCode {E ι κ : Type*} [CommSemiring E] [Fintype κ] (L : Matrix ι κ E) :
    Submodule E (ι → E) :=
  LinearMap.range L.mulVecLin

theorem genMatrixCode_def {E ι κ : Type*} [CommSemiring E] [Fintype κ] (L : Matrix ι κ E) :
    genMatrixCode L = LinearMap.range L.mulVecLin := by rfl

@[simp, grind =] theorem mem_genMatrixCode {E ι κ : Type*} [CommSemiring E] [Fintype κ]
    {L : Matrix ι κ E} {α : ι → E} :
    α ∈ genMatrixCode L ↔ ∃ γ : κ → E, L *ᵥ γ = α :=
  LinearMap.mem_range

/-- The $F$-subspace $U \le_F E^{\kappa}$ spanned over $F$ by all rows of
$L \in \mathrm{Mat}_{\iota, \kappa}(E)$. -/
def rowSpanSubspace (F : Type*) [Semiring F] {E ι κ : Type*} [AddCommMonoid E] [Module F E]
    (L : Matrix ι κ E) : Submodule F (κ → E) :=
  Submodule.span F (Set.range L)

theorem rowSpanSubspace_def (F : Type*) [Semiring F] {E ι κ : Type*} [AddCommMonoid E]
    [Module F E] (L : Matrix ι κ E) :
    rowSpanSubspace F L = Submodule.span F (Set.range L) := by rfl

theorem row_mem_rowSpanSubspace (F : Type*) [Semiring F] {E ι κ : Type*} [AddCommMonoid E]
    [Module F E] (L : Matrix ι κ E) (i : ι) :
    L i ∈ rowSpanSubspace F L :=
  Submodule.subset_span ⟨i, rfl⟩

@[simp, grind =] theorem rowSpanSubspace_le_iff {F E ι κ : Type*} [Semiring F] [AddCommMonoid E]
    [Module F E] {L : Matrix ι κ E} {U : Submodule F (κ → E)} :
    rowSpanSubspace F L ≤ U ↔ ∀ i : ι, L i ∈ U :=
  Submodule.span_le.trans Set.range_subset_iff

private def rowCombLinearMap (F : Type*) [CommSemiring F] {E ι κ : Type*} [Semiring E]
    [Algebra F E] [Fintype ι] (L : Matrix ι κ E) : (ι → F) →ₗ[F] (κ → E) where
  toFun x := ∑ i : ι, x i • L i
  map_add' x y := by ext j; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [Finset.smul_sum, mul_smul]

private lemma finrank_map_of_injective {K V W : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f)
    (P : Submodule K V) : Module.finrank K (P.map f) = Module.finrank K P := by
  let e : P ≃ₗ[K] P.map f :=
    (LinearEquiv.ofInjective (f ∘ₗ P.subtype) (hf.comp Subtype.val_injective)).trans
      (LinearEquiv.ofEq _ _ (by ext y; simp))
  exact e.symm.finrank_eq

private lemma range_rowCombLinearMap {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (L : Matrix ι κ E) :
    LinearMap.range (rowCombLinearMap F L) = rowSpanSubspace F L := by
  classical
  refine le_antisymm ?_ (rowSpanSubspace_le_iff.mpr fun i ↦ ⟨Pi.single i (1 : F), ?_⟩)
  · rintro _ ⟨x, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (row_mem_rowSpanSubspace F L i)
  · ext j
    simp only [rowCombLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma dotProduct_rowCombLinearMap {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [Fintype κ] (L : Matrix ι κ E) (x : ι → F) (γ : κ → E) :
    rowCombLinearMap F L x ⬝ᵥ γ = extVecLinearMap F E ι x ⬝ᵥ (L *ᵥ γ) := by
  simp only [dotProduct, rowCombLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Algebra.smul_def, extVecLinearMap_apply, Matrix.mulVec]
  calc ∑ j : κ, (∑ i : ι, (algebraMap F E) (x i) * L i j) * γ j
      = ∑ j : κ, ∑ i : ι, (algebraMap F E) (x i) * (L i j * γ j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = ∑ i : ι, ∑ j : κ, (algebraMap F E) (x i) * (L i j * γ j) := Finset.sum_comm
    _ = ∑ i : ι, (algebraMap F E) (x i) * ∑ j : κ, L i j * γ j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

private lemma le_euclideanDual_symm {K ι : Type*} [CommSemiring K] [Fintype ι]
    {A B : Submodule K (ι → K)} :
    A ≤ Submodule.euclideanDual B ↔ B ≤ Submodule.euclideanDual A :=
  ⟨fun h b hb ↦ Submodule.mem_euclideanDual.mpr fun a ha ↦
      dotProduct_comm b a ▸ Submodule.mem_euclideanDual.mp (h ha) b hb,
   fun h a ha ↦ Submodule.mem_euclideanDual.mpr fun b hb ↦
      dotProduct_comm a b ▸ Submodule.mem_euclideanDual.mp (h hb) a ha⟩

private lemma extClosedOrderIso_span_singleton {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (x : ι → F) :
    (extClosedOrderIso (E := E) F ι (Submodule.span F {x})).1 =
      Submodule.span E {extVecLinearMap F E ι x} := by
  rw [coe_extClosedOrderIso]
  refine le_antisymm (Submodule.span_le.mpr ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span ⟨x, Submodule.mem_span_singleton_self x, rfl⟩))
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have heq : extVecLinearMap F E ι (c • x) = algebraMap F E c • extVecLinearMap F E ι x := by
    ext i; simp [Algebra.smul_def]
  exact heq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma extVecLinearMap_mem_euclideanDual_iff {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] (D : Submodule E (ι → E)) (x : ι → F) :
    extVecLinearMap F E ι x ∈ Submodule.euclideanDual D ↔
      x ∈ Submodule.euclideanDual ((extClosedOrderIso F ι).symm
        ⟨gabidulinClosure F (D : Set (ι → E)), isExtClosedSubspace_gabidulinClosure F _⟩) := by
  let W_D : Submodule F (ι → F) := (extClosedOrderIso F ι).symm
    ⟨gabidulinClosure F (D : Set (ι → E)), isExtClosedSubspace_gabidulinClosure F _⟩
  have hW_D : (extClosedOrderIso (E := E) F ι W_D).1 = gabidulinClosure F (D : Set (ι → E)) := by
    simp [W_D]
  rw [← Submodule.span_singleton_le_iff_mem, ← extClosedOrderIso_span_singleton,
    le_euclideanDual_symm]
  have hclosed : IsExtClosedSubspace F
      (Submodule.euclideanDual (extClosedOrderIso (E := E) F ι (Submodule.span F {x})).1) :=
    isExtClosedSubspace_euclideanDual (extClosedOrderIso F ι (Submodule.span F {x})).2
  change ((D : Set (ι → E)) ⊆
      Submodule.euclideanDual (extClosedOrderIso (E := E) F ι (Submodule.span F {x})).1) ↔
    x ∈ Submodule.euclideanDual W_D
  rw [← gabidulinClosure_le_iff hclosed, ← le_euclideanDual_symm, ← hW_D,
    euclideanDual_extClosedOrderIso]
  exact ((extClosedOrderIso (E := E) F ι).le_iff_le).trans
    (Submodule.span_singleton_le_iff_mem _ _)

private lemma rowComb_mem_euclideanDual_iff {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [Fintype κ] (L : Matrix ι κ E) (S : Submodule E (κ → E)) (x : ι → F) :
    rowCombLinearMap F L x ∈ Submodule.euclideanDual S ↔
      x ∈ Submodule.euclideanDual ((extClosedOrderIso F ι).symm
        ⟨gabidulinClosure F ((S.map L.mulVecLin : Submodule E (ι → E)) : Set (ι → E)),
          isExtClosedSubspace_gabidulinClosure F _⟩) := by
  rw [← extVecLinearMap_mem_euclideanDual_iff (S.map L.mulVecLin) x, Submodule.mem_euclideanDual,
    Submodule.mem_euclideanDual]
  refine ⟨fun hx α hα ↦ ?_, fun hx γ hγ ↦ ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := Submodule.mem_map.mp hα
    rw [Matrix.mulVecLin_apply, dotProduct_comm, ← dotProduct_rowCombLinearMap, dotProduct_comm]
    exact hx γ hγ
  · rw [dotProduct_comm, dotProduct_rowCombLinearMap, dotProduct_comm]
    exact hx (L.mulVecLin γ) (Submodule.mem_map_of_mem hγ)

private lemma mulVecLin_injective_of_finrank_genMatrixCode {E ι κ : Type*} [Field E]
    [Fintype κ] {L : Matrix ι κ E} (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ) :
    Function.Injective L.mulVecLin := by
  rw [← LinearMap.ker_eq_bot]
  have h := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  rw [← genMatrixCode_def, hdim, Module.finrank_fintype_fun_eq_card] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

private lemma finrank_gabidulinClosure_genMatrixCode {F E ι κ : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] [Fintype κ] {L : Matrix ι κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card ι : ℤ)) :
    Module.finrank E (gabidulinClosure F (genMatrixCode L : Set (ι → E))) = Fintype.card ι := by
  set C := genMatrixCode L
  have hbdd : BddBelow {(Module.finrank E (gabidulinClosure F (D : Set (ι → E))) : ℤ) |
      (D : Submodule E (ι → E)) (_ : D ≤ C)
      (_ : (Module.finrank E D : ℤ) = (Fintype.card κ : ℤ))} :=
    ⟨0, by rintro _ ⟨_, -, -, rfl⟩; exact Nat.cast_nonneg _⟩
  have hle : gabidulinGRW F C (Fintype.card κ : ℤ) ≤
      (Module.finrank E (gabidulinClosure F (C : Set (ι → E))) : ℤ) := by
    rw [gabidulinGRW_apply]; exact csInf_le hbdd ⟨C, le_rfl, by exact_mod_cast hdim, rfl⟩
  have hup : Module.finrank E (gabidulinClosure F (C : Set (ι → E))) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card E)
  omega

private lemma rowCombLinearMap_injective {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [Fintype κ] {L : Matrix ι κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card ι : ℤ)) :
    Function.Injective (rowCombLinearMap F L) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have htop_dual : Submodule.euclideanDual (⊤ : Submodule E (κ → E)) = ⊥ := by
    have h := Submodule.finrank_add_finrank_euclideanDual (⊤ : Submodule E (κ → E))
    rw [finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hx_mem : rowCombLinearMap F L x ∈ Submodule.euclideanDual (⊤ : Submodule E (κ → E)) := by
    rw [htop_dual, Submodule.mem_bot]; exact LinearMap.mem_ker.mp hx
  rw [rowComb_mem_euclideanDual_iff] at hx_mem
  have hmap_top : (⊤ : Submodule E (κ → E)).map L.mulVecLin = genMatrixCode L := by
    rw [Submodule.map_top, genMatrixCode_def]
  let W_C : Submodule F (ι → F) := (extClosedOrderIso F ι).symm
    ⟨gabidulinClosure F (genMatrixCode L : Set (ι → E)), isExtClosedSubspace_gabidulinClosure F _⟩
  rw [hmap_top] at hx_mem
  have hVW : (extClosedOrderIso (E := E) F ι W_C).1 =
      gabidulinClosure F (genMatrixCode L : Set (ι → E)) := by simp [W_C]
  have hdim_WC : Module.finrank F W_C = Fintype.card ι := by
    rw [← finrank_extClosedOrderIso (E := E) F ι W_C, hVW]
    exact finrank_gabidulinClosure_genMatrixCode hdim hfull
  have hdim_dual := Submodule.finrank_add_finrank_euclideanDual W_C
  have hbot_dual : Submodule.euclideanDual W_C = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rwa [hbot_dual, Submodule.mem_bot] at hx_mem

/-- When $C = \mathrm{genMatrixCode}\,L \le_E E^{\iota}$ satisfies $\dim_E(C) = |\kappa|$ and
$\mathbf{d}_{|\kappa|}^G(C) = |\iota|$, the $F$-row-span subspace
$U = \mathrm{rowSpanSubspace}\,F\,L$ has $F$-dimension $|\iota|$. -/
theorem finrank_rowSpanSubspace_eq {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [Fintype κ] {L : Matrix ι κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card ι : ℤ)) :
    Module.finrank F (rowSpanSubspace F L) = Fintype.card ι := by
  let e : (ι → F) ≃ₗ[F] rowSpanSubspace F L :=
    (LinearEquiv.ofInjective (rowCombLinearMap F L)
      (rowCombLinearMap_injective hdim hfull)).trans
      (LinearEquiv.ofEq _ _ (range_rowCombLinearMap L))
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card]

private lemma finrank_rowSpanSubspace_inf_add_gabidulinClosure {F E ι κ : Type*} [Field F]
    [Field E] [Algebra F E] [Fintype ι] [Fintype κ] {L : Matrix ι κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card ι : ℤ))
    (W : Submodule E (κ → E)) :
    Module.finrank F ↥(rowSpanSubspace F L ⊓ W.restrictScalars F) +
      Module.finrank E (gabidulinClosure F
        (((Submodule.euclideanDual W).map L.mulVecLin : Submodule E (ι → E)) : Set (ι → E))) =
      Fintype.card ι := by
  set D : Submodule E (ι → E) := (Submodule.euclideanDual W).map L.mulVecLin
  let W_D : Submodule F (ι → F) := (extClosedOrderIso F ι).symm
    ⟨gabidulinClosure F (D : Set (ι → E)), isExtClosedSubspace_gabidulinClosure F _⟩
  have hcomap : (W.restrictScalars F).comap (rowCombLinearMap F L) =
      Submodule.euclideanDual W_D := by
    ext x
    change rowCombLinearMap F L x ∈ W ↔ x ∈ Submodule.euclideanDual W_D
    rw [← Submodule.euclideanDual_euclideanDual W]
    exact rowComb_mem_euclideanDual_iff L (Submodule.euclideanDual W) x
  have hmap_comap :
      ((W.restrictScalars F).comap (rowCombLinearMap F L)).map (rowCombLinearMap F L) =
        rowSpanSubspace F L ⊓ W.restrictScalars F := by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf,
      ← range_rowCombLinearMap L, LinearMap.mem_range]
    exact ⟨fun ⟨x, hxW, hv⟩ ↦ ⟨⟨x, hv⟩, hv ▸ hxW⟩, fun ⟨⟨x, hv⟩, hxW⟩ ↦ ⟨x, hv.symm ▸ hxW, hv⟩⟩
  have hdim_inf : Module.finrank F ↥(rowSpanSubspace F L ⊓ W.restrictScalars F) =
      Module.finrank F (Submodule.euclideanDual W_D) := by
    rw [← hmap_comap, hcomap, finrank_map_of_injective (rowCombLinearMap_injective hdim hfull)]
  have hVW : (extClosedOrderIso (E := E) F ι W_D).1 =
      gabidulinClosure F (D : Set (ι → E)) := by simp [W_D]
  have hdim_WD : Module.finrank F W_D =
      Module.finrank E (gabidulinClosure F (D : Set (ι → E))) := by
    rw [← finrank_extClosedOrderIso (E := E) F ι W_D, hVW]
  have hdual := Submodule.finrank_add_finrank_euclideanDual W_D
  omega

/-- Equivalence of $(h, r)$-evasiveness of the row-span subspace
$U = \mathrm{rowSpanSubspace}\,F\,L$ and the Gabidulin generalized rank weight lower bound
$\mathbf{d}_{|\kappa| - h}^G(\mathrm{genMatrixCode}\,L) \ge |\iota| - r$ for
$h \in [0, |\kappa|]$. -/
theorem isEvasiveSubspace_rowSpanSubspace_iff_le_gabidulinGRW {F E ι κ : Type*} [Field F]
    [Field E] [Algebra F E] [Fintype ι] [Fintype κ] {L : Matrix ι κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card ι : ℤ))
    {h r : ℤ} (hh : h ∈ Set.Icc 0 (Fintype.card κ : ℤ)) :
    IsEvasiveSubspace F (rowSpanSubspace F L) h r ↔
      (Fintype.card ι : ℤ) - r ≤
        gabidulinGRW F (genMatrixCode L) ((Fintype.card κ : ℤ) - h) := by
  set C := genMatrixCode L
  obtain ⟨h_nat, rfl⟩ := Int.eq_ofNat_of_zero_le hh.1
  have hh_nat : h_nat ≤ Fintype.card κ := Int.ofNat_le.mp hh.2
  have hL_inj := mulVecLin_injective_of_finrank_genMatrixCode hdim
  set T : Set ℤ := {(Module.finrank E (gabidulinClosure F (D : Set (ι → E))) : ℤ) |
    (D : Submodule E (ι → E)) (_ : D ≤ C)
    (_ : (Module.finrank E D : ℤ) = (Fintype.card κ : ℤ) - (h_nat : ℤ))}
  have hT_bdd : BddBelow T := ⟨0, by rintro _ ⟨_, -, -, rfl⟩; exact Nat.cast_nonneg _⟩
  have hkh_le : Fintype.card κ - h_nat ≤ Module.finrank E C := by omega
  obtain ⟨f₀, hf₀⟩ := exists_linearIndependent_of_le_finrank (R := E) (M := C) hkh_le
  let D₀ : Submodule E (ι → E) := (Submodule.span E (Set.range f₀)).map C.subtype
  have hD₀_dim : Module.finrank E D₀ = Fintype.card κ - h_nat := by
    rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hf₀, Fintype.card_fin]
  have hT_ne : T.Nonempty := ⟨_, D₀, Submodule.map_subtype_le C _, by omega, rfl⟩
  rw [gabidulinGRW_apply]
  change IsEvasiveSubspace F (rowSpanSubspace F L) (h_nat : ℤ) r ↔
    (Fintype.card ι : ℤ) - r ≤ sInf T
  refine ⟨fun hev ↦ le_csInf hT_ne ?_, fun hle W hWdim ↦ ?_⟩
  · rintro _ ⟨D, hDC, hDdim, rfl⟩
    let S : Submodule E (κ → E) := D.comap L.mulVecLin
    have hmap_S : S.map L.mulVecLin = D := by
      ext α; simp only [Submodule.mem_map, Submodule.mem_comap, S]
      refine ⟨fun ⟨γ, hγ, hα⟩ ↦ hα ▸ hγ, fun hα ↦ ?_⟩
      obtain ⟨γ, rfl⟩ := mem_genMatrixCode.mp (hDC hα); exact ⟨γ, hα, rfl⟩
    have hdim_S : Module.finrank E S = Fintype.card κ - h_nat := by
      have h1 := finrank_map_of_injective hL_inj S; rw [hmap_S] at h1; omega
    set W := Submodule.euclideanDual S
    have hdual_W : Submodule.euclideanDual W = S := Submodule.euclideanDual_euclideanDual S
    have hdim_W : (Module.finrank E W : ℤ) = (h_nat : ℤ) := by
      have h1 : Module.finrank E S + Module.finrank E W = Fintype.card κ :=
        Submodule.finrank_add_finrank_euclideanDual S
      omega
    have hinf_le := hev W hdim_W
    have hsum := finrank_rowSpanSubspace_inf_add_gabidulinClosure hdim hfull W
    rw [hdual_W, hmap_S] at hsum; omega
  · set D : Submodule E (ι → E) := (Submodule.euclideanDual W).map L.mulVecLin
    have hDC : D ≤ C := fun _ hα ↦ by
      obtain ⟨γ, -, rfl⟩ := Submodule.mem_map.mp hα; exact ⟨γ, rfl⟩
    have hDdim : (Module.finrank E D : ℤ) = (Fintype.card κ : ℤ) - (h_nat : ℤ) := by
      have h1 : Module.finrank E D = Module.finrank E (Submodule.euclideanDual W) :=
        finrank_map_of_injective hL_inj _
      have h2 := Submodule.finrank_add_finrank_euclideanDual W; omega
    have hcs := csInf_le hT_bdd ⟨D, hDC, hDdim, rfl⟩
    have hsum : Module.finrank F ↥(rowSpanSubspace F L ⊓ W.restrictScalars F) +
        Module.finrank E (gabidulinClosure F (D : Set (ι → E))) = Fintype.card ι :=
      finrank_rowSpanSubspace_inf_add_gabidulinClosure hdim hfull W
    omega

/-- Wei-duality equivalence $\mathbf{d}_{|\kappa| - h}^G(C) \ge |\iota| - r \leftrightarrow
\mathbf{d}_{r - h + 1}^G(C^{\perp}) \ge r + 2$ for a Gabidulin code $C \le_E E^{\iota}$ of
dimension $|\kappa|$ when $0 \le h \le \min(|\kappa| - 1, r)$ and
$|\kappa| \le |\iota| + h - r - 1$. -/
theorem le_gabidulinGRW_iff_le_euclideanDual {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] (C : Submodule E (ι → E)) {h r : ℤ} (hh0 : 0 ≤ h)
    (hmin : h ≤ min ((Module.finrank E C : ℤ) - 1) r)
    (hkr : (Module.finrank E C : ℤ) ≤ (Fintype.card ι : ℤ) + h - r - 1) :
    (Fintype.card ι : ℤ) - r ≤ gabidulinGRW F C ((Module.finrank E C : ℤ) - h) ↔
      r + 2 ≤ gabidulinGRW F (Submodule.euclideanDual C) (r - h + 1) := by
  have hhk : 1 * (h + 1) ≤ (Module.finrank E C : ℤ) := by
    have := le_trans hmin (min_le_left _ _); omega
  have hhr : h ≤ r := le_trans hmin (min_le_right _ _)
  have hiff := isEvasiveGalois_iff_le_dual (Nat.cast_nonneg _) (Nat.cast_nonneg _) zero_lt_one
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl)
    (isIntGaloisConnection_gabidulinGRW_dualProfile F C) hh0 hhr hhk (by omega)
  rw [isEvasiveGalois_iff] at hiff
  have heq1 : (Module.finrank E C : ℤ) - 1 * (h + 1) + 1 = (Module.finrank E C : ℤ) - h := by ring
  have heq2 : (1 : ℤ) * (r - h) + 1 = r - h + 1 := by ring
  rw [heq1, heq2] at hiff
  exact ⟨fun hge ↦ hiff.mp ⟨hhk, hge⟩, fun hge ↦ (hiff.mpr hge).2⟩

/-- Three-way equivalence of $(h, r)$-evasiveness of the row-span subspace
$U = \mathrm{rowSpanSubspace}\,F\,L$, the primal generalized rank weight bound
$\mathbf{d}_{|\kappa| - h}^G(C) \ge |\iota| - r$, and the dual generalized rank weight bound
$\mathbf{d}_{r - h + 1}^G(C^{\perp}) \ge r + 2$ for $C = \mathrm{genMatrixCode}\,L$. -/
theorem isEvasiveSubspace_rowSpanSubspace_tfae {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [Fintype κ] {L : Matrix ι κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card ι : ℤ))
    {h r : ℤ} (hh0 : 0 ≤ h) (hmin : h ≤ min ((Fintype.card κ : ℤ) - 1) r)
    (hkr : (Fintype.card κ : ℤ) ≤ (Fintype.card ι : ℤ) + h - r - 1) :
    List.TFAE
      [IsEvasiveSubspace F (rowSpanSubspace F L) h r,
        (Fintype.card ι : ℤ) - r ≤
          gabidulinGRW F (genMatrixCode L) ((Fintype.card κ : ℤ) - h),
        r + 2 ≤ gabidulinGRW F (Submodule.euclideanDual (genMatrixCode L)) (r - h + 1)] := by
  have hk1 : h ≤ (Fintype.card κ : ℤ) - 1 := le_trans hmin (min_le_left _ _)
  have h12 := isEvasiveSubspace_rowSpanSubspace_iff_le_gabidulinGRW hdim hfull
    (r := r) ⟨hh0, by omega⟩
  have hdimZ : (Module.finrank E (genMatrixCode L) : ℤ) = (Fintype.card κ : ℤ) := by
    exact_mod_cast hdim
  have h23 := le_gabidulinGRW_iff_le_euclideanDual (F := F) (genMatrixCode L) hh0
    (by rwa [hdimZ]) (by rwa [hdimZ])
  rw [hdimZ] at h23
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- For $h \in [0, |\kappa| - 1]$, the $(|\kappa| - h)$-th generalized rank weight of
$C = \mathrm{genMatrixCode}\,L$ is at most $|\iota| - h$, with equality if and only if
$\mathrm{rowSpanSubspace}\,F\,L$ is $(h, h)$-evasive. -/
theorem gabidulinGRW_le_and_isEvasiveSubspace_self_iff {F E ι κ : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype ι] [Fintype κ] {L : Matrix ι κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card ι : ℤ))
    {h : ℤ} (hh : h ∈ Set.Icc 0 ((Fintype.card κ : ℤ) - 1)) :
    gabidulinGRW F (genMatrixCode L) ((Fintype.card κ : ℤ) - h) ≤ (Fintype.card ι : ℤ) - h ∧
      (IsEvasiveSubspace F (rowSpanSubspace F L) h h ↔
        gabidulinGRW F (genMatrixCode L) ((Fintype.card κ : ℤ) - h) =
          (Fintype.card ι : ℤ) - h) := by
  rcases hh with ⟨hh0, hhk1⟩
  set C := genMatrixCode L
  have hdimZ : (Module.finrank E C : ℤ) = (Fintype.card κ : ℤ) := by exact_mod_cast hdim
  have hhk : 1 * (h + 1) ≤ (Module.finrank E C : ℤ) := by omega
  have heq : (Module.finrank E C : ℤ) - 1 * (h + 1) + 1 = (Fintype.card κ : ℤ) - h := by omega
  have hle := apply_le_sub_of_mul_add_one_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) zero_lt_one
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl) hh0 hhk
  have hself := isEvasiveGalois_self_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) zero_lt_one
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl) hh0 hhk
  rw [heq] at hle hself
  have h12 := isEvasiveSubspace_rowSpanSubspace_iff_le_gabidulinGRW hdim hfull
    (r := h) ⟨hh0, by omega⟩
  rw [isEvasiveGalois_iff, heq] at hself
  exact ⟨hle, h12.trans ⟨fun hge ↦ hself.mp ⟨hhk, hge⟩, fun heq' ↦ (hself.mpr heq').2⟩⟩

/-- Equality characterization of $(h, h)$-evasiveness of $\mathrm{rowSpanSubspace}\,F\,L$ via
$\mathbf{d}_{|\kappa| - h}^G(\mathrm{genMatrixCode}\,L) = |\iota| - h$. -/
theorem isEvasiveSubspace_self_iff_eq {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [Fintype κ] {L : Matrix ι κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card ι : ℤ))
    {h : ℤ} (hh : h ∈ Set.Icc 0 ((Fintype.card κ : ℤ) - 1)) :
    IsEvasiveSubspace F (rowSpanSubspace F L) h h ↔
      gabidulinGRW F (genMatrixCode L) ((Fintype.card κ : ℤ) - h) =
        (Fintype.card ι : ℤ) - h :=
  (gabidulinGRW_le_and_isEvasiveSubspace_self_iff hdim hfull hh).2

/-- If $\mathrm{rowSpanSubspace}\,F\,L$ is $(h, r)$-evasive with $h \in [0, |\kappa| - 1]$, then
$h \le r$ and $\mathrm{rowSpanSubspace}\,F\,L$ is $(h - a, r - a)$-evasive for all
$a \in [0, h]$. -/
theorem le_and_isEvasiveSubspace_sub {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [Fintype κ] {L : Matrix ι κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card ι : ℤ))
    {h r : ℤ} (hh : h ∈ Set.Icc 0 ((Fintype.card κ : ℤ) - 1))
    (hev : IsEvasiveSubspace F (rowSpanSubspace F L) h r) :
    h ≤ r ∧
      ∀ a ∈ Set.Icc 0 h, IsEvasiveSubspace F (rowSpanSubspace F L) (h - a) (r - a) := by
  rcases hh with ⟨hh0, hhk1⟩
  set C := genMatrixCode L
  have hdimZ : (Module.finrank E C : ℤ) = (Fintype.card κ : ℤ) := by exact_mod_cast hdim
  have hge := (isEvasiveSubspace_rowSpanSubspace_iff_le_gabidulinGRW hdim hfull
    ⟨hh0, by omega⟩).mp hev
  have hevG : IsEvasiveGalois (Module.finrank E C : ℤ) (Fintype.card ι : ℤ) 1
      (gabidulinGRW F C) h r := by
    rw [isEvasiveGalois_iff]
    have heq : (Module.finrank E C : ℤ) - 1 * (h + 1) + 1 = (Fintype.card κ : ℤ) - h := by omega
    exact heq ▸ ⟨by omega, hge⟩
  obtain ⟨hhr, hsub⟩ := le_and_isEvasiveGalois_sub_of_isEvasiveGalois
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) zero_lt_one
    (isIntGaloisConnection_gabidulin F C) (gabidulinDIP_zero F C)
    (fun _ hl ↦ gabidulinDIP_step_le F C hl) hh0 hevG
  refine ⟨hhr, fun a ⟨ha0, hah⟩ ↦ ?_⟩
  have hsub_a := isEvasiveGalois_iff.mp (hsub a ⟨ha0, hah⟩)
  have heq : (Module.finrank E C : ℤ) - 1 * (h - a + 1) + 1 =
      (Fintype.card κ : ℤ) - (h - a) := by omega
  rw [heq] at hsub_a
  exact (isEvasiveSubspace_rowSpanSubspace_iff_le_gabidulinGRW hdim hfull
    ⟨by omega, by omega⟩).mpr hsub_a.2

end EvasiveSubspaces

/-! ### Field rank-metric bridges and the scattered bound for $(h, h)$-evasive subspaces -/

section FieldRankMetricBridges

/-- Canonical $R$-linear isomorphism $(R^{\mu})^{\Omega} \simeq_R \mathrm{Mat}_{\mu, \Omega}(R)$
identifying a tuple $\alpha \in (R^{\mu})^{\Omega}$ with the matrix whose $j$-th column is
$\alpha_j$. -/
def colVecToMatrix {R μ Ω : Type*} [Semiring R] : (Ω → μ → R) ≃ₗ[R] Matrix μ Ω R where
  toFun α i j := α j i
  invFun M j i := M i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem colVecToMatrix_def {R μ Ω : Type*} [Semiring R] :
    (colVecToMatrix : (Ω → μ → R) → Matrix μ Ω R) = fun α i j ↦ α j i := by rfl

@[simp, grind =] theorem colVecToMatrix_apply {R μ Ω : Type*} [Semiring R]
    (α : Ω → μ → R) (i : μ) (j : Ω) : colVecToMatrix α i j = α j i := by rfl

@[simp, grind =] theorem colVecToMatrix_symm_apply {R μ Ω : Type*} [Semiring R]
    (M : Matrix μ Ω R) (j : Ω) (i : μ) : colVecToMatrix.symm M j i = M i j := by rfl

/-- Under `colVecToMatrix`, the elementwise rank support $\sigma(\alpha)$ coincides with the
matrix column space $\mathrm{col}(\mathrm{colVecToMatrix}(\alpha))$. -/
@[simp] theorem rankSupportElem_eq_matrixColSpace {R μ Ω : Type*} [Semiring R]
    (α : Ω → μ → R) : rankSupportElem R α = matrixColSpace (colVecToMatrix α) := by
  rw [rankSupportElem_def, matrixColSpace_def]; rfl

/-- Under `colVecToMatrix`, the subset rank support $\mathrm{Supp}(D)$ coincides with the matrix
column support $\mathrm{CSupp}(\mathrm{colVecToMatrix}(D))$. -/
theorem rankSupport_eq_matrixColSupport {R μ Ω : Type*} [Semiring R] (D : Set (Ω → μ → R)) :
    rankSupport R D = matrixColSupport (colVecToMatrix '' D) := by
  rw [rankSupport_def, matrixColSupport_def, iSup_image]
  simp only [rankSupportElem_eq_matrixColSpace]

/-- Under `colVecToMatrix`, the constant product submodule $U^{\Omega}$ maps onto the Delsarte
column-space submodule $\delta(U)$. -/
theorem map_piConstSubmodule_colVecToMatrix {R μ Ω : Type*} [Semiring R]
    (U : Submodule R (μ → R)) :
    (piConstSubmodule Ω U).map (colVecToMatrix (R := R) (μ := μ) (Ω := Ω)).toLinearMap =
      matrixDelta (ν := Ω) U := by
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_piConstSubmodule,
    mem_matrixDelta, matrixColSpace_le_iff]
  refine ⟨?_, fun hM ↦ ⟨colVecToMatrix.symm M, hM, colVecToMatrix.apply_symm_apply M⟩⟩
  rintro ⟨α, hα, rfl⟩; exact hα

private lemma spanFinrank_eq_finrank_of_field {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (p : Submodule F V) :
    p.spanFinrank = Module.finrank F p := by
  classical
  obtain ⟨S, hScard, hSspan⟩ :=
    (IsNoetherian.noetherian p).exists_span_finset_card_eq_spanFinrank
  have h1 : Module.finrank F p ≤ p.spanFinrank := by
    calc Module.finrank F p = Module.finrank F (Submodule.span F (S : Set V)) := by rw [hSspan]
      _ ≤ S.card := (finrank_span_le_card (R := F) (S : Set V)).trans_eq (by simp)
      _ = p.spanFinrank := hScard
  let b := Module.Basis.ofVectorSpace F p
  let T : Finset V := Finset.univ.image fun i ↦ (b i : V)
  have hTspan : Submodule.span F (T : Set V) = p := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) (fun v hv ↦ ?_)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact (b i).2
    · have hv_top : (⟨v, hv⟩ : p) ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
      have hv_map : v ∈ (Submodule.span F (Set.range b)).map p.subtype := ⟨⟨v, hv⟩, hv_top, rfl⟩
      rw [Submodule.map_span] at hv_map
      have himg : p.subtype '' Set.range b = (T : Set V) := by
        ext x
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Submodule.coe_subtype, T,
          Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rwa [himg] at hv_map
  have h2 : p.spanFinrank ≤ Module.finrank F p :=
    (Submodule.spanFinrank_le_card_of_span_eq hTspan).trans
      (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Module.finrank_eq_card_basis b]))
  omega

private lemma spanFinrank_top_pi_field {F μ : Type*} [Field F] [Fintype μ] :
    (⊤ : Submodule F (μ → F)).spanFinrank = Fintype.card μ := by
  rw [spanFinrank_eq_finrank_of_field, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- Over a field $F$ with finite index types $\mu$ and $\Omega$, the generalized rank weight
function `genRankWeight C` of $C \le_F (F^{\mu})^{\Omega}$ coincides with the Delsarte generalized
matrix weight `delsarteGMW` of its matrix image. -/
theorem genRankWeight_eq_delsarteGMW {F μ Ω : Type*} [Field F] [Finite μ] [Finite Ω]
    (C : Submodule F (Ω → μ → F)) :
    genRankWeight C = delsarteGMW (C.map colVecToMatrix.toLinearMap) := by
  ext r; rw [genRankWeight_def, delsarteGMW_apply]; congr 1; ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨D, hDC, hDr, rfl⟩
    let D' : Submodule F (Matrix μ Ω F) := D.map colVecToMatrix.toLinearMap
    have hsupp : (D' : Set (Matrix μ Ω F)) = colVecToMatrix '' (D : Set (Ω → μ → F)) := rfl
    refine ⟨D', Submodule.map_mono hDC, ?_, ?_⟩
    · rwa [LinearEquiv.finrank_map_eq, ← spanFinrank_eq_finrank_of_field]
    · rw [spanFinrank_eq_finrank_of_field, rankSupport_eq_matrixColSupport, hsupp]
  · rintro ⟨D', hD'C, hD'r, rfl⟩
    let D : Submodule F (Ω → μ → F) := D'.map colVecToMatrix.symm.toLinearMap
    have hDC : D ≤ C := fun α hα ↦ by
      obtain ⟨M, hM, rfl⟩ := Submodule.mem_map.mp hα
      obtain ⟨β, hβ, rfl⟩ := Submodule.mem_map.mp (hD'C hM)
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      exact hβ
    have hmapD : colVecToMatrix '' (D : Set (Ω → μ → F)) = (D' : Set (Matrix μ Ω F)) := by
      ext M; simp [D]
    refine ⟨D, hDC, ?_, ?_⟩
    · rwa [spanFinrank_eq_finrank_of_field, LinearEquiv.finrank_map_eq]
    · rw [spanFinrank_eq_finrank_of_field, rankSupport_eq_matrixColSupport, hmapD]

/-- Over a field $F$ with finite index types $\mu$ and $\Omega$, the rank profile `rankProfile C`
of $C \le_F (F^{\mu})^{\Omega}$ coincides with the Delsarte dimension/rank-support profile
`delsarteDRP` of its matrix image. -/
theorem rankProfile_eq_delsarteDRP {F μ Ω : Type*} [Field F] [Finite μ] [Finite Ω]
    (C : Submodule F (Ω → μ → F)) :
    rankProfile C = delsarteDRP (C.map colVecToMatrix.toLinearMap) := by
  ext l; rw [rankProfile_def, delsarteDRP_apply]; congr 1; ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨U, hUl, hx⟩ ↦ ⟨U, by rwa [← spanFinrank_eq_finrank_of_field], ?_⟩,
    fun ⟨U, hUl, hx⟩ ↦ ⟨U, by rwa [spanFinrank_eq_finrank_of_field], ?_⟩⟩
  · rw [← hx, spanFinrank_eq_finrank_of_field, ← map_piConstSubmodule_colVecToMatrix,
      ← Submodule.map_inf _ colVecToMatrix.injective, LinearEquiv.finrank_map_eq]
  · rw [← hx, spanFinrank_eq_finrank_of_field, ← map_piConstSubmodule_colVecToMatrix,
      ← Submodule.map_inf _ colVecToMatrix.injective, LinearEquiv.finrank_map_eq]

/-- Over a field $F$, `IsMRDCode Ω C` recovers the Delsarte MRD criterion
$\dim_F(C) = |\Omega|(|\mu| - \mathbf{d}_1^M(Q) + 1)$ for $Q = \mathrm{colVecToMatrix}(C)$. -/
theorem isMRDCode_iff_delsarteGMW {F μ Ω : Type*} [Field F] [Fintype μ] [Fintype Ω]
    (C : Submodule F (Ω → μ → F)) :
    IsMRDCode Ω C ↔ C ≠ ⊥ ∧ (Module.finrank F C : ℤ) = (Fintype.card Ω : ℤ) *
      ((Fintype.card μ : ℤ) - delsarteGMW (C.map colVecToMatrix.toLinearMap) 1 + 1) := by
  rw [isMRDCode_iff, spanFinrank_eq_finrank_of_field, spanFinrank_top_pi_field,
    minRankWeight_def, genRankWeight_eq_delsarteGMW]

/-- Over a field $F$, `IsQMRDCode Ω C` recovers the Delsarte quasi-MRD criterion on
$Q = \mathrm{colVecToMatrix}(C)$. -/
theorem isQMRDCode_iff_delsarteGMW {F μ Ω : Type*} [Field F] [Fintype μ] [Fintype Ω]
    (C : Submodule F (Ω → μ → F)) :
    IsQMRDCode Ω C ↔ C ≠ ⊥ ∧ ¬ ((Fintype.card Ω : ℤ) ∣ (Module.finrank F C : ℤ)) ∧
      ⌈(Module.finrank F C : ℚ) / (Fintype.card Ω : ℚ)⌉ =
        (Fintype.card μ : ℤ) - delsarteGMW (C.map colVecToMatrix.toLinearMap) 1 + 1 := by
  rw [isQMRDCode_iff, spanFinrank_eq_finrank_of_field, spanFinrank_top_pi_field,
    minRankWeight_def, genRankWeight_eq_delsarteGMW]

/-- Over a field $F$, `IsNMRDCode Ω C` recovers the Delsarte near-MRD criterion on
$Q = \mathrm{colVecToMatrix}(C)$. -/
theorem isNMRDCode_iff_delsarteGMW {F μ Ω : Type*} [Field F] [Fintype μ] [Fintype Ω]
    (C : Submodule F (Ω → μ → F)) :
    IsNMRDCode Ω C ↔ C ≠ ⊥ ∧ (Module.finrank F C : ℤ) = (Fintype.card Ω : ℤ) *
        ((Fintype.card μ : ℤ) - delsarteGMW (C.map colVecToMatrix.toLinearMap) 1) ∧
      (delsarteGMW (C.map colVecToMatrix.toLinearMap) 1 ≤ (Fintype.card μ : ℤ) - 2 →
        delsarteGMW (C.map colVecToMatrix.toLinearMap) ((Fintype.card Ω : ℤ) + 1) =
          delsarteGMW (C.map colVecToMatrix.toLinearMap) 1 + 2) := by
  rw [isNMRDCode_iff, spanFinrank_eq_finrank_of_field, spanFinrank_top_pi_field,
    minRankWeight_def, genRankWeight_eq_delsarteGMW]

/-- Over a field $F$, `IsIMRDCode Ω C i` recovers the Delsarte $i$-MRD criterion on
$Q = \mathrm{colVecToMatrix}(C)$. -/
theorem isIMRDCode_iff_delsarteGMW {F μ Ω : Type*} [Field F] [Fintype μ] [Fintype Ω]
    (C : Submodule F (Ω → μ → F)) (i : ℤ) :
    IsIMRDCode Ω C i ↔
      C ≠ ⊥ ∧ i ∈ Set.Icc 1 ⌈(Module.finrank F C : ℚ) / (Fintype.card Ω : ℚ)⌉ ∧
        delsarteGMW (C.map colVecToMatrix.toLinearMap) ((i - 1) * (Fintype.card Ω : ℤ) + 1) =
          (Fintype.card μ : ℤ) - ⌈(Module.finrank F C : ℚ) / (Fintype.card Ω : ℚ)⌉ + i := by
  rw [isIMRDCode_iff, spanFinrank_eq_finrank_of_field, spanFinrank_top_pi_field,
    genRankWeight_eq_delsarteGMW]

/-- Over a field $F$, `IsEvasiveRankCode Ω C h r` recovers the Delsarte $(h, r)$-evasiveness
criterion on $Q = \mathrm{colVecToMatrix}(C)$. -/
theorem isEvasiveRankCode_iff_delsarteGMW {F μ Ω : Type*} [Field F] [Fintype μ] [Fintype Ω]
    (C : Submodule F (Ω → μ → F)) (h r : ℤ) :
    IsEvasiveRankCode Ω C h r ↔
      (Fintype.card Ω : ℤ) * (h + 1) ≤ (Module.finrank F C : ℤ) ∧
        (Fintype.card μ : ℤ) - r ≤ delsarteGMW (C.map colVecToMatrix.toLinearMap)
          ((Module.finrank F C : ℤ) - (Fintype.card Ω : ℤ) * (h + 1) + 1) := by
  rw [isEvasiveRankCode_iff, spanFinrank_eq_finrank_of_field, spanFinrank_top_pi_field,
    genRankWeight_eq_delsarteGMW]

/-- Index reduction identity
$\mathbf{d}_{\dim_F(Q) - |\Omega|(h + 1) + 1}^M(Q) = \mathbf{d}_{\dim_E(A) - h}^G(A)$ for the
associated Delsarte code $Q = \mathrm{associatedDelsarteCode}\,b\,A$ whenever
$h \in [0, \dim_E(A) - 1]$. -/
theorem delsarteGMW_associatedDelsarteCode_evasive_index {F E μ Ω : Type*} [Field F] [Field E]
    [Algebra F E] [Finite μ] [Fintype Ω] (b : Module.Basis Ω F E) (A : Submodule E (μ → E))
    {h : ℤ} (hh : h ∈ Set.Icc 0 ((Module.finrank E A : ℤ) - 1)) :
    delsarteGMW (associatedDelsarteCode b A)
        ((Module.finrank F (associatedDelsarteCode b A) : ℤ) -
          (Fintype.card Ω : ℤ) * (h + 1) + 1) =
      gabidulinGRW F A ((Module.finrank E A : ℤ) - h) := by
  rcases hh with ⟨hh0, hhp1⟩
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr (card_basis_pos b)
  set n : ℤ := (Fintype.card Ω : ℤ)
  set p : ℤ := (Module.finrank E A : ℤ)
  have hk_eq : (Module.finrank F (associatedDelsarteCode b A) : ℤ) = n * p := by
    dsimp only [n, p]; exact_mod_cast finrank_associatedDelsarteCode b A
  rw [hk_eq]
  have ha_ge0 : 0 ≤ n * p - n * (h + 1) + 1 := by
    have hmul : 0 ≤ n * (p - (h + 1)) := Int.mul_nonneg (by omega) (by omega)
    have heq : n * p - n * (h + 1) + 1 = n * (p - (h + 1)) + 1 := by ring
    omega
  have ha_le : n * p - n * (h + 1) + 1 ≤ n * p := by
    have hmul : n * 1 ≤ n * (h + 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  rw [delsarteGMW_associatedDelsarteCode b A ⟨ha_ge0, ha_le⟩]
  have hceil : ⌈((n * p - n * (h + 1) + 1 : ℤ) : ℚ) / (n : ℚ)⌉ = p - h :=
    le_antisymm ((ceil_div_le_iff hn_pos).mpr (by linarith))
      ((le_ceil_div_iff hn_pos).mpr (by linarith))
  simp only [n, Int.cast_natCast] at hceil
  simp only [n]; rw [hceil]

/-- For $A = \mathrm{genMatrixCode}\,L \le_E E^{\mu}$ with $\dim_E(A) = |\kappa|$,
$\mathbf{d}_{|\kappa|}^G(A) = |\mu|$, and $h \in [0, |\kappa| - 1]$, the row-span subspace
$U = \mathrm{rowSpanSubspace}\,F\,L$ is $(h, r)$-evasive in $E^{\kappa}$ if and only if the
associated rank-metric code is $(h, r)$-evasive. -/
theorem isEvasiveSubspace_iff_isEvasiveRankCode_associated {F E μ Ω κ : Type*} [Field F]
    [Field E] [Algebra F E] [Fintype μ] [Fintype Ω] [Fintype κ] (b : Module.Basis Ω F E)
    {L : Matrix μ κ E} (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card μ : ℤ))
    {h r : ℤ} (hh : h ∈ Set.Icc 0 ((Fintype.card κ : ℤ) - 1)) :
    IsEvasiveSubspace F (rowSpanSubspace F L) h r ↔
      IsEvasiveRankCode Ω
        ((associatedDelsarteCode b (genMatrixCode L)).map colVecToMatrix.symm.toLinearMap)
        h r := by
  rcases hh with ⟨hh0, hhk1⟩
  set A := genMatrixCode L
  set Q := associatedDelsarteCode b A
  set C_rank : Submodule F (Ω → μ → F) := Q.map colVecToMatrix.symm.toLinearMap
  have hmap : C_rank.map colVecToMatrix.toLinearMap = Q := by ext M; simp [C_rank]
  have hdim_C : (Module.finrank F C_rank : ℤ) =
      (Fintype.card Ω : ℤ) * (Fintype.card κ : ℤ) := by
    rw [LinearEquiv.finrank_map_eq]
    exact_mod_cast (finrank_associatedDelsarteCode b A).trans (by rw [hdim])
  have hdim_Q : (Module.finrank F Q : ℤ) = (Module.finrank F C_rank : ℤ) := by
    rw [LinearEquiv.finrank_map_eq]
  have hdim_A : (Module.finrank E A : ℤ) = (Fintype.card κ : ℤ) := by exact_mod_cast hdim
  rw [isEvasiveSubspace_rowSpanSubspace_iff_le_gabidulinGRW hdim hfull ⟨hh0, by omega⟩,
    isEvasiveRankCode_iff_delsarteGMW, hmap, ← hdim_Q,
    delsarteGMW_associatedDelsarteCode_evasive_index b A ⟨hh0, by omega⟩, hdim_A, hdim_Q, hdim_C]
  have hmul : (Fintype.card Ω : ℤ) * (h + 1) ≤ (Fintype.card Ω : ℤ) * (Fintype.card κ : ℤ) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
  exact ⟨fun hge ↦ ⟨hmul, hge⟩, fun ⟨_, hge⟩ ↦ hge⟩

/-- Scattered rank lower bound for an $(h, h)$-evasive field rank-metric code
$C \le_F (F^{\mu})^{\Omega}$ with $h \in [0, |\mu| - 2]$: either
$|\mu|(h + 1) \le \dim_F(C)$ or $C = \top$. -/
theorem scattered_bound_rankCode_field {F μ Ω : Type*} [Field F] [Fintype μ] [Fintype Ω]
    (C : Submodule F (Ω → μ → F)) {h : ℤ} (hh : h ∈ Set.Icc 0 ((Fintype.card μ : ℤ) - 2))
    (hev : IsEvasiveRankCode Ω C h h) :
    (Fintype.card μ : ℤ) * (h + 1) ≤ (Module.finrank F C : ℤ) ∨ C = ⊤ := by
  by_cases hC_top : C = ⊤
  · exact Or.inr hC_top
  · left
    set Q : Submodule F (Matrix μ Ω F) := C.map colVecToMatrix.toLinearMap
    set Q' : Submodule F (Matrix μ Ω F) := delsarteDual Q
    have hdim_C : Module.finrank F Q = Module.finrank F C := LinearEquiv.finrank_map_eq _ _
    have hsum_dual : Module.finrank F Q + Module.finrank F Q' = Fintype.card μ * Fintype.card Ω :=
      finrank_add_finrank_delsarteDual Q
    have hpi_dim : Module.finrank F (Ω → μ → F) = Fintype.card μ * Fintype.card Ω := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_fintype_fun_eq_card, mul_comm]
    have hC_lt : Module.finrank F C < Fintype.card μ * Fintype.card Ω := by
      by_contra hge
      have hle := (Submodule.finrank_le C).trans_eq hpi_dim
      exact hC_top (Submodule.eq_top_of_finrank_eq (by omega))
    have hΩ_pos : 0 < Fintype.card Ω := by
      by_contra h0; have hΩ0 : Fintype.card Ω = 0 := by omega
      rw [hΩ0, Nat.mul_zero] at hC_lt; omega
    have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr hΩ_pos
    have hevM := (isEvasiveRankCode_iff_delsarteGMW C h h).mp hev
    have hevG : IsEvasiveGalois (Module.finrank F Q : ℤ) (Fintype.card μ : ℤ)
        (Fintype.card Ω : ℤ) (delsarteGMW Q) h h := by
      rw [isEvasiveGalois_iff, hdim_C]; exact hevM
    have hkm : (Module.finrank F Q : ℤ) ≤ (Fintype.card Ω : ℤ) * (Fintype.card μ : ℤ) - 1 := by
      have hltZ : (Module.finrank F Q : ℤ) < (Fintype.card μ : ℤ) * (Fintype.card Ω : ℤ) := by
        rw [hdim_C]; exact_mod_cast hC_lt
      linarith
    have he_ge : h + 2 ≤ delsarteGMW Q' 1 :=
      (isEvasiveGalois_self_iff_le_dual_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn_pos
        (isIntGaloisConnection_delsarte Q) (delsarteDRP_zero Q)
        (fun _ hl ↦ delsarteDRP_step_le Q hl)
        (isIntGaloisConnection_delsarteGMW_dualProfile Q) hh
        (by rw [hdim_C]; exact hevM.1) hkm).mp hevG
    let C_dual : Submodule F (Ω → μ → F) := Q'.map colVecToMatrix.symm.toLinearMap
    have hC_dual_map : C_dual.map colVecToMatrix.toLinearMap = Q' := by ext M; simp [C_dual]
    have hC_dual_dim : C_dual.spanFinrank = Module.finrank F Q' := by
      rw [spanFinrank_eq_finrank_of_field, LinearEquiv.finrank_map_eq]
    have hC_dual_ne : C_dual ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Submodule.spanFinrank_bot] at hC_dual_dim; omega
    have hsing := (spanFinrank_le_pi_sub_minRankWeight hC_dual_ne).1.trans
      (spanFinrank_le_pi_sub_minRankWeight hC_dual_ne).2
    rw [hC_dual_dim, spanFinrank_top_pi_field, minRankWeight_def,
      genRankWeight_eq_delsarteGMW, hC_dual_map] at hsing
    have hsumZ : (Module.finrank F C : ℤ) + (Module.finrank F Q' : ℤ) =
        (Fintype.card μ : ℤ) * (Fintype.card Ω : ℤ) := by
      rw [← hdim_C]; exact_mod_cast hsum_dual
    exact (Int.mul_le_mul_of_nonneg_left (show h + 1 ≤ delsarteGMW Q' 1 - 1 by omega)
      (Nat.cast_nonneg _)).trans (by linarith)

/-- Scattered upper bound for $(h, h)$-evasive row-span subspaces with respect to an ordered basis
$b : \mathrm{Basis}\,\Omega\,F\,E$: for $h \in [0, |\mu| - 2]$ with $h \le |\kappa|$, both the
integer inequality $\dim_F(U)(h + 1) \le |\Omega| \cdot |\kappa|$ (or $\mathrm{genMatrixCode}\,L =
\top$) and the rational inequality $\dim_F(U) \le |\Omega| |\kappa| / (h + 1)$ (or
$\mathrm{genMatrixCode}\,L = \top$) hold. -/
theorem scattered_bound_evasive_subspace {F E μ Ω κ : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype μ] [Fintype Ω] [Fintype κ] (b : Module.Basis Ω F E) {L : Matrix μ κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card μ : ℤ))
    {h : ℤ} (hh : h ∈ Set.Icc 0 ((Fintype.card μ : ℤ) - 2)) (hhκ : h ≤ (Fintype.card κ : ℤ))
    (hev : IsEvasiveSubspace F (rowSpanSubspace F L) h h) :
    ((Module.finrank F (rowSpanSubspace F L) : ℤ) * (h + 1) ≤
        (Fintype.card Ω : ℤ) * (Fintype.card κ : ℤ) ∨ genMatrixCode L = ⊤) ∧
      ((Module.finrank F (rowSpanSubspace F L) : ℚ) ≤
        ((Fintype.card Ω * Fintype.card κ : ℕ) : ℚ) / ((h : ℚ) + 1) ∨ genMatrixCode L = ⊤) := by
  have hU_dim := finrank_rowSpanSubspace_eq hdim hfull
  have hh_lt : h ≤ (Fintype.card κ : ℤ) - 1 := by
    by_contra hge
    have heq : h = (Fintype.card κ : ℤ) := by omega
    have htop_dim : (Module.finrank E (⊤ : Submodule E (κ → E)) : ℤ) = h := by
      rw [finrank_top, Module.finrank_fintype_fun_eq_card]; exact heq.symm
    have hinf := hev ⊤ htop_dim
    have htop_res : (⊤ : Submodule E (κ → E)).restrictScalars F = ⊤ := rfl
    rw [htop_res, inf_top_eq, hU_dim] at hinf
    rcases hh with ⟨_, hhm⟩; omega
  set C_rank : Submodule F (Ω → μ → F) :=
    (associatedDelsarteCode b (genMatrixCode L)).map colVecToMatrix.symm.toLinearMap
  have hevC : IsEvasiveRankCode Ω C_rank h h :=
    (isEvasiveSubspace_iff_isEvasiveRankCode_associated b hdim hfull ⟨hh.1, hh_lt⟩).mp hev
  have hC_dim : Module.finrank F C_rank = Fintype.card Ω * Fintype.card κ := by
    rw [LinearEquiv.finrank_map_eq, finrank_associatedDelsarteCode, hdim]
  have hint : (Module.finrank F (rowSpanSubspace F L) : ℤ) * (h + 1) ≤
      (Fintype.card Ω : ℤ) * (Fintype.card κ : ℤ) ∨ genMatrixCode L = ⊤ := by
    rcases scattered_bound_rankCode_field C_rank hh hevC with hle | htop
    · left; rw [hU_dim]
      have hC_dimZ : (Module.finrank F C_rank : ℤ) =
          (Fintype.card Ω : ℤ) * (Fintype.card κ : ℤ) := by exact_mod_cast hC_dim
      rwa [← hC_dimZ]
    · right
      have htop_dim : Module.finrank F C_rank = Fintype.card Ω * Fintype.card μ := by
        rw [htop, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, Module.finrank_fintype_fun_eq_card]
      have hκμ : Fintype.card κ = Fintype.card μ :=
        Nat.eq_of_mul_eq_mul_left (card_basis_pos b) (hC_dim.symm.trans htop_dim)
      exact Submodule.eq_top_of_finrank_eq
        (hdim.trans (hκμ.trans (Module.finrank_fintype_fun_eq_card E).symm))
  refine ⟨hint, ?_⟩
  rcases hint with hle | htop
  · left
    have hpos : (0 : ℚ) < (h : ℚ) + 1 := by
      have hh0 : (0 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh.1
      linarith
    rw [le_div_iff₀ hpos]
    have hleQ : ((Module.finrank F (rowSpanSubspace F L) : ℤ) * (h + 1) : ℚ) ≤
        ((Fintype.card Ω : ℤ) * (Fintype.card κ : ℤ) : ℚ) := by exact_mod_cast hle
    push_cast at hleQ ⊢
    exact hleQ
  · exact Or.inr htop

/-- Basis-free formulation of the scattered bound for $(h, h)$-evasive row-span subspaces over a
finite-dimensional field extension $E / F$ in terms of $\dim_F(E)$. -/
theorem scattered_bound_evasive_subspace_finrank {F E μ κ : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Fintype μ] [Fintype κ] {L : Matrix μ κ E}
    (hdim : Module.finrank E (genMatrixCode L) = Fintype.card κ)
    (hfull : gabidulinGRW F (genMatrixCode L) (Fintype.card κ : ℤ) = (Fintype.card μ : ℤ))
    {h : ℤ} (hh : h ∈ Set.Icc 0 ((Fintype.card μ : ℤ) - 2)) (hhκ : h ≤ (Fintype.card κ : ℤ))
    (hev : IsEvasiveSubspace F (rowSpanSubspace F L) h h) :
    ((Module.finrank F (rowSpanSubspace F L) : ℤ) * (h + 1) ≤
        (Module.finrank F E : ℤ) * (Fintype.card κ : ℤ) ∨ genMatrixCode L = ⊤) ∧
      ((Module.finrank F (rowSpanSubspace F L) : ℚ) ≤
        ((Module.finrank F E * Fintype.card κ : ℕ) : ℚ) / ((h : ℚ) + 1) ∨
        genMatrixCode L = ⊤) := by
  let b := Module.Basis.ofVectorSpace F E
  have hb := scattered_bound_evasive_subspace b hdim hfull hh hhκ hev
  rwa [← Module.finrank_eq_card_basis b] at hb

end FieldRankMetricBridges

/-! ### Concrete maximum $1$-scattered subspace witness over $\mathbb{F}_8 / \mathbb{F}_2$ -/

section ScatteredSharpnessWitness

private local instance instFactPrimeTwoEvasive : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def f8Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 3 + Polynomial.X + 1

private lemma natDegree_f8Poly : f8Poly.natDegree = 3 := by
  rw [f8Poly]; compute_degree!

private lemma monic_f8Poly : f8Poly.Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, natDegree_f8Poly, f8Poly]
  compute_degree!

private lemma irreducible_of_natDegree_three {K : Type*} [Field K] {f : Polynomial K}
    (hdeg : f.natDegree = 3) (hroot : ∀ x : K, f.eval x ≠ 0) : Irreducible f := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hnot_unit : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine Irreducible.mk hnot_unit fun a b hab ↦ ?_
  have ha0 : a ≠ 0 := fun h ↦ hf0 (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h ↦ hf0 (by simp [hab, h])
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha_deg : a.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg] at ha0 ⊢
    exact Or.inl (IsUnit.map Polynomial.C (Ne.isUnit fun hc ↦ ha0 (by simp [hc])))
  · by_cases hb_deg : b.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg] at hb0 ⊢
      exact Or.inr (IsUnit.map Polynomial.C (Ne.isUnit fun hc ↦ hb0 (by simp [hc])))
    · exfalso
      rcases (show a.natDegree = 1 ∨ b.natDegree = 1 by omega) with hd1 | hd1
      · have hc1 : a.coeff 1 ≠ 0 := hd1 ▸ Polynomial.leadingCoeff_ne_zero.mpr ha0
        have hev : f.eval (-(a.coeff 0) / a.coeff 1) = 0 := by
          rw [hab, Polynomial.eval_mul, Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le]
          simp [div_eq_mul_inv, mul_comm (a.coeff 1), hc1]
        exact hroot _ hev
      · have hc1 : b.coeff 1 ≠ 0 := hd1 ▸ Polynomial.leadingCoeff_ne_zero.mpr hb0
        have hev : f.eval (-(b.coeff 0) / b.coeff 1) = 0 := by
          rw [hab, Polynomial.eval_mul, Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le]
          simp [div_eq_mul_inv, mul_comm (b.coeff 1), hc1]
        exact hroot _ hev

private lemma irreducible_f8Poly : Irreducible f8Poly := by
  refine irreducible_of_natDegree_three natDegree_f8Poly fun x ↦ ?_
  rw [f8Poly, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  fin_cases x <;> decide

private local instance instFactIrreducibleF8Poly : Fact (Irreducible f8Poly) :=
  ⟨irreducible_f8Poly⟩

private noncomputable def f8Basis : Module.Basis (Fin 3) (ZMod 2) (AdjoinRoot f8Poly) :=
  (AdjoinRoot.powerBasis' monic_f8Poly).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim monic_f8Poly).trans natDegree_f8Poly))

private noncomputable def f8ScatteredMatrix : Matrix (Fin 3) (Fin 2) (AdjoinRoot f8Poly) :=
  ![![f8Basis 0, 0], ![0, f8Basis 0], ![f8Basis 1, f8Basis 2]]

private lemma f8Basis_zero_eq_one : f8Basis 0 = 1 := by
  rw [f8Basis, Module.Basis.reindex_apply, PowerBasis.coe_basis]; simp

private lemma add_self_adjoinRoot_f8Poly (x : AdjoinRoot f8Poly) : x + x = 0 := by
  have h2 : (2 : AdjoinRoot f8Poly) = 0 :=
    (map_ofNat (algebraMap (ZMod 2) (AdjoinRoot f8Poly)) 2).symm.trans
      (by rw [show (2 : ZMod 2) = 0 by decide, map_zero])
  rw [← two_mul, h2, zero_mul]

private lemma f8ScatteredWitness_aux :
    let L := f8ScatteredMatrix
    let A := genMatrixCode L
    let U := rowSpanSubspace (ZMod 2) L
    let C_rank : Submodule (ZMod 2) (Fin 3 → Fin 3 → ZMod 2) :=
      (associatedDelsarteCode f8Basis A).map colVecToMatrix.symm.toLinearMap
    Module.finrank (AdjoinRoot f8Poly) A = 2 ∧ A ≠ ⊥ ∧ A ≠ ⊤ ∧
      gabidulinGRW (ZMod 2) A 2 = 3 ∧ Module.finrank (ZMod 2) U = 3 ∧
      IsEvasiveSubspace (ZMod 2) U 1 1 ∧ IsEvasiveRankCode (Fin 3) C_rank 1 1 ∧
      Module.finrank (ZMod 2) U * (1 + 1) = Fintype.card (Fin 3) * Fintype.card (Fin 2) := by
  dsimp only
  set L := f8ScatteredMatrix
  set A := genMatrixCode L
  set U := rowSpanSubspace (ZMod 2) L
  set C_rank : Submodule (ZMod 2) (Fin 3 → Fin 3 → ZMod 2) :=
    (associatedDelsarteCode f8Basis A).map colVecToMatrix.symm.toLinearMap
  have hL_inj : Function.Injective L.mulVecLin := fun u v huv ↦ by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at huv
    ext j
    fin_cases j
    · simpa [L, f8ScatteredMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        f8Basis_zero_eq_one] using congr_fun huv 0
    · simpa [L, f8ScatteredMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        f8Basis_zero_eq_one] using congr_fun huv 1
  have hdimA : Module.finrank (AdjoinRoot f8Poly) A = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    rw [← genMatrixCode_def, LinearMap.ker_eq_bot.mpr hL_inj, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  have hA_ne_bot : A ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdimA; omega
  have hA_ne_top : A ≠ ⊤ := fun htop ↦ by
    have h3 : Module.finrank (AdjoinRoot f8Poly)
        (⊤ : Submodule (AdjoinRoot f8Poly) (Fin 3 → AdjoinRoot f8Poly)) = 3 := by
      rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [htop, h3] at hdimA; omega
  have hspan_top : ∀ W : Submodule (ZMod 2) (Fin 3 → ZMod 2),
      ![(1 : ZMod 2), 0, 0] ∈ W → ![(0 : ZMod 2), 1, 0] ∈ W → ![(0 : ZMod 2), 0, 1] ∈ W →
        W = ⊤ := fun W he0 he1 he2 ↦ eq_top_iff.mpr fun x _ ↦ by
    have hx : x = x 0 • ![(1 : ZMod 2), 0, 0] + x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    exact hx ▸ W.add_mem (W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)) (W.smul_mem _ he2)
  have hLv0 : L *ᵥ ![1, 0] = ![f8Basis 0, 0, f8Basis 1] := by
    ext i; fin_cases i <;>
      simp [L, f8ScatteredMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hLv1 : L *ᵥ ![0, 1] = ![0, f8Basis 0, f8Basis 2] := by
    ext i; fin_cases i <;>
      simp [L, f8ScatteredMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfullA : gabidulinGRW (ZMod 2) A 2 = 3 := by
    have hclA : gabidulinClosure (ZMod 2) (A : Set (Fin 3 → AdjoinRoot f8Poly)) = ⊤ := by
      let W := (extClosedOrderIso (ZMod 2) (Fin 3)).symm
        ⟨gabidulinClosure (ZMod 2) (A : Set (Fin 3 → AdjoinRoot f8Poly)),
          isExtClosedSubspace_gabidulinClosure (ZMod 2) _⟩
      have hVW : (extClosedOrderIso (E := AdjoinRoot f8Poly) (ZMod 2) (Fin 3) W).1 =
          gabidulinClosure (ZMod 2) (A : Set (Fin 3 → AdjoinRoot f8Poly)) := by simp [W]
      have hv0 : ![f8Basis 0, 0, f8Basis 1] ∈
          (extClosedOrderIso (E := AdjoinRoot f8Poly) (ZMod 2) (Fin 3) W).1 :=
        hLv0 ▸ hVW ▸ subset_gabidulinClosure (ZMod 2) _ ⟨![1, 0], rfl⟩
      have hv1 : ![0, f8Basis 0, f8Basis 2] ∈
          (extClosedOrderIso (E := AdjoinRoot f8Poly) (ZMod 2) (Fin 3) W).1 :=
        hLv1 ▸ hVW ▸ subset_gabidulinClosure (ZMod 2) _ ⟨![0, 1], rfl⟩
      rw [mem_extClosedOrderIso_iff f8Basis W] at hv0 hv1
      have he0 : ![(1 : ZMod 2), 0, 0] ∈ W := by
        convert hv0 0 using 1; ext i; fin_cases i <;> simp
      have he1 : ![(0 : ZMod 2), 1, 0] ∈ W := by
        convert hv1 0 using 1; ext i; fin_cases i <;> simp
      have he2 : ![(0 : ZMod 2), 0, 1] ∈ W := by
        convert hv0 1 using 1; ext i; fin_cases i <;> simp
      rw [← hVW, hspan_top W he0 he1 he2, extClosedOrderIso_top]
    rw [gabidulinGRW_apply]
    have hset : {(Module.finrank (AdjoinRoot f8Poly)
          (gabidulinClosure (ZMod 2) (D : Set (Fin 3 → AdjoinRoot f8Poly))) : ℤ) |
        (D : Submodule (AdjoinRoot f8Poly) (Fin 3 → AdjoinRoot f8Poly)) (_ : D ≤ A)
        (_ : (Module.finrank (AdjoinRoot f8Poly) D : ℤ) = 2)} = {3} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨A, le_rfl, by exact_mod_cast hdimA, ?_⟩, ?_⟩
      · rw [hclA, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; rfl
      · rintro _ ⟨D, hDA, hD2, rfl⟩
        rw [Submodule.eq_of_le_of_finrank_eq hDA (by omega), hclA, finrank_top,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; rfl
    rw [hset, csInf_singleton]
  have hdimA' : Module.finrank (AdjoinRoot f8Poly) (genMatrixCode L) = Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]; exact hdimA
  have hfullA' : gabidulinGRW (ZMod 2) (genMatrixCode L) (Fintype.card (Fin 2) : ℤ) =
      (Fintype.card (Fin 3) : ℤ) := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact hfullA
  have hdimU : Module.finrank (ZMod 2) U = 3 :=
    (finrank_rowSpanSubspace_eq hdimA' hfullA').trans (Fintype.card_fin 3)
  have hdual_grw : 3 ≤ gabidulinGRW (ZMod 2) (Submodule.euclideanDual A) 1 := by
    let w₀ : Fin 3 → AdjoinRoot f8Poly := ![f8Basis 1, f8Basis 2, f8Basis 0]
    have hw₀_mem : w₀ ∈ Submodule.euclideanDual A := by
      rw [Submodule.mem_euclideanDual]; rintro _ ⟨γ, rfl⟩
      rw [Matrix.mulVecLin_apply]
      have hdot : (L *ᵥ γ) ⬝ᵥ w₀ =
          (f8Basis 1 * γ 0 + f8Basis 2 * γ 1) + (f8Basis 1 * γ 0 + f8Basis 2 * γ 1) := by
        simp [L, f8ScatteredMatrix, w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, f8Basis_zero_eq_one]
        ring
      rw [hdot]; exact add_self_adjoinRoot_f8Poly _
    have hdual_dim : Module.finrank (AdjoinRoot f8Poly) (Submodule.euclideanDual A) = 1 := by
      have h := Submodule.finrank_add_finrank_euclideanDual A
      rw [hdimA, Fintype.card_fin] at h; omega
    have hcl_w₀ : gabidulinClosure (ZMod 2)
        (Submodule.euclideanDual A : Set (Fin 3 → AdjoinRoot f8Poly)) = ⊤ := by
      let W := (extClosedOrderIso (ZMod 2) (Fin 3)).symm
        ⟨gabidulinClosure (ZMod 2) (Submodule.euclideanDual A : Set (Fin 3 → AdjoinRoot f8Poly)),
          isExtClosedSubspace_gabidulinClosure (ZMod 2) _⟩
      have hVW : (extClosedOrderIso (E := AdjoinRoot f8Poly) (ZMod 2) (Fin 3) W).1 =
          gabidulinClosure (ZMod 2)
            (Submodule.euclideanDual A : Set (Fin 3 → AdjoinRoot f8Poly)) := by simp [W]
      have hw₀_cl : w₀ ∈ (extClosedOrderIso (E := AdjoinRoot f8Poly) (ZMod 2) (Fin 3) W).1 :=
        hVW ▸ subset_gabidulinClosure (ZMod 2) _ hw₀_mem
      rw [mem_extClosedOrderIso_iff f8Basis W] at hw₀_cl
      have he0 : ![(1 : ZMod 2), 0, 0] ∈ W := by
        convert hw₀_cl 1 using 1; ext i; fin_cases i <;> simp [w₀]
      have he1 : ![(0 : ZMod 2), 1, 0] ∈ W := by
        convert hw₀_cl 2 using 1; ext i; fin_cases i <;> simp [w₀]
      have he2 : ![(0 : ZMod 2), 0, 1] ∈ W := by
        convert hw₀_cl 0 using 1; ext i; fin_cases i <;> simp [w₀]
      rw [← hVW, hspan_top W he0 he1 he2, extClosedOrderIso_top]
    rw [gabidulinGRW_apply]
    have hset : {(Module.finrank (AdjoinRoot f8Poly)
          (gabidulinClosure (ZMod 2) (D : Set (Fin 3 → AdjoinRoot f8Poly))) : ℤ) |
        (D : Submodule (AdjoinRoot f8Poly) (Fin 3 → AdjoinRoot f8Poly))
        (_ : D ≤ Submodule.euclideanDual A)
        (_ : (Module.finrank (AdjoinRoot f8Poly) D : ℤ) = 1)} = {3} := by
      refine Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨Submodule.euclideanDual A, le_rfl, by exact_mod_cast hdual_dim, ?_⟩, ?_⟩
      · rw [hcl_w₀, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; rfl
      · rintro _ ⟨D, hDle, hD1, rfl⟩
        rw [Submodule.eq_of_le_of_finrank_eq hDle (by omega), hcl_w₀, finrank_top,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; rfl
    rw [hset, csInf_singleton]
  have hprimal_grw : (Fintype.card (Fin 3) : ℤ) - 1 ≤
      gabidulinGRW (ZMod 2) A ((Fintype.card (Fin 2) : ℤ) - 1) := by
    have h23 := (le_gabidulinGRW_iff_le_euclideanDual (F := ZMod 2) A (h := 1) (r := 1)
      (by omega) (by rw [hdimA]; simp) (by rw [hdimA, Fintype.card_fin]; omega)).mpr
      (show 1 + 2 ≤ gabidulinGRW (ZMod 2) (Submodule.euclideanDual A) (1 - 1 + 1) from hdual_grw)
    rw [hdimA] at h23
    rw [Fintype.card_fin 2]
    exact h23
  have hevU : IsEvasiveSubspace (ZMod 2) U 1 1 :=
    (isEvasiveSubspace_rowSpanSubspace_iff_le_gabidulinGRW hdimA' hfullA' (by simp)).mpr
      hprimal_grw
  have hevC : IsEvasiveRankCode (Fin 3) C_rank 1 1 :=
    (isEvasiveSubspace_iff_isEvasiveRankCode_associated f8Basis hdimA' hfullA'
      (h := 1) (r := 1) (by simp)).mp hevU
  exact ⟨hdimA, hA_ne_bot, hA_ne_top, hfullA, hdimU, hevU, hevC, by rw [hdimU]; rfl⟩

/-- Joint non-vacuity and sharpness witness over $\mathbb{F}_8 / \mathbb{F}_2$: there exist a
degree-$3$ field extension $E / \mathbb{F}_2$ and a $3 \times 2$ matrix $L$ over $E$ generating a
proper $2$-dimensional Gabidulin code $A \subsetneq E^3$ with $\mathbf{d}_2^G(A) = 3$, whose
$\mathbb{F}_2$-row span $U \le_{\mathbb{F}_2} E^2$ is $(1, 1)$-evasive of $\mathbb{F}_2$-dimension
$3$, whose associated rank-metric code is $(1, 1)$-evasive, and which attains exact equality
$\dim_{\mathbb{F}_2}(U) \cdot (1 + 1) = 3 \cdot 2$ in the scattered bound. -/
theorem exists_maximum_scattered_subspace_witness :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E)
      (b : Module.Basis (Fin 3) (ZMod 2) E) (L : Matrix (Fin 3) (Fin 2) E),
      let A := genMatrixCode L
      let U := rowSpanSubspace (ZMod 2) L
      let C_rank : Submodule (ZMod 2) (Fin 3 → Fin 3 → ZMod 2) :=
        (associatedDelsarteCode b A).map colVecToMatrix.symm.toLinearMap
      Module.finrank E A = 2 ∧ A ≠ ⊥ ∧ A ≠ ⊤ ∧
        gabidulinGRW (ZMod 2) A 2 = 3 ∧ Module.finrank (ZMod 2) U = 3 ∧
        IsEvasiveSubspace (ZMod 2) U 1 1 ∧ IsEvasiveRankCode (Fin 3) C_rank 1 1 ∧
        Module.finrank (ZMod 2) U * (1 + 1) = Fintype.card (Fin 3) * Fintype.card (Fin 2) :=
  ⟨AdjoinRoot f8Poly, inferInstance, inferInstance, f8Basis, f8ScatteredMatrix,
    f8ScatteredWitness_aux⟩

end ScatteredSharpnessWitness

end Papers.arxiv_2607_02377
