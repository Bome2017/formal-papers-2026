module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.StabilizerCodes
public import Papers.arxiv_2605_23119.QuadraticCodes

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.Ring

/-!
# Stabilizer Formalism for $q$-ary EAQECCs with Noisy Ebits (Section 3)

Formalization of Section 3 (lines 346–450) of Guanmin Guo and Ruihu Li, *Construction of EAQECCs
with imperfect ebits* (`arXiv:2605.23119v1`).

## Main declarations

- `Papers.arxiv_2605_23119.isMatchingSubgroup_of_properlyMatching`,
  `Papers.arxiv_2605_23119.card_pauliSubgroup_of_pauliTau_eq`,
  `Papers.arxiv_2605_23119.isMatchingSubgroup_of_subspace`,
  `Papers.arxiv_2605_23119.isProperlyMatchingSubgroup_of_subspace`: properly-matching-to-matching
  implication, stabilizer cardinality `|𝒮| = q^m` from projective image dimension, and subspace
  matching criteria (for `CombinedPauliGroup`, `IsMatchingSubgroup`, `IsFaithfulMatchingSubgroup`,
  `IsProperlyMatchingSubgroup`, `EAQECCNe`, and `EAQECCNe.codeDim`, see `Defs.lean`).
- `Papers.arxiv_2605_23119.EAQECCNe.finrank_joint_stabilizerCodeSpace`,
  `Papers.arxiv_2605_23119.EAQECCNe.min_le_joint_stabilizerDistance`: joint code dimension
  `q^{n - c - l}` and minimum-distance bound `min d_{ea} (d_b + 1) ≤ d_joint`.
- `Papers.arxiv_2605_23119.theorem_3_combination_eaqeccNe`: general Pauli-group combination
  theorem constructing `EAQECCNe` for arbitrary Abelian scalar-free Bob subgroups over `q = p^r`
  (Theorem 3).
- `Papers.arxiv_2605_23119.theorem_3_subspace_eaqeccNe`: `F`-subspace corollary of
  `theorem_3_combination_eaqeccNe`.
- `Papers.arxiv_2605_23119.remark_1_case_1`, `Papers.arxiv_2605_23119.remark_1_case_2`:
  specialization to the two Lai–Brun imperfect-ebit schemes (Remark 1).
- `Papers.arxiv_2605_23119.theorem_4_symplectic_eaqeccNe`: symplectic-geometry formulation
  (Theorem 4).
- `Papers.arxiv_2605_23119.theorem_5_additive_eaqeccNe`,
  `Papers.arxiv_2605_23119.theorem_5_additive_eaqeccNe_charTwo`: additive-code formulation over
  `𝔽_{q²}` (Theorem 5).
- `Papers.arxiv_2605_23119.corollary_1_linear_eaqeccNe`: Hermitian linear-code formulation over
  `𝔽_{q²}` (Corollary 1).

## Source correspondence

`arXiv:2605.23119v1`, Section 3 (lines 346–450):
- Section 3.1 (System Model & Definition 5): `isMatchingSubgroup_of_properlyMatching`,
  `isMatchingSubgroup_of_subspace`, `isProperlyMatchingSubgroup_of_subspace` (shared types
  `CombinedPauliGroup`, `IsMatchingSubgroup`, `IsFaithfulMatchingSubgroup`,
  `IsProperlyMatchingSubgroup` in `Defs.lean`).
- Section 3.2 (Theorems 3–5, Remark 1, Corollary 1): `card_pauliSubgroup_of_pauliTau_eq`,
  `EAQECCNe.finrank_joint_stabilizerCodeSpace`, `EAQECCNe.min_le_joint_stabilizerDistance`,
  `theorem_3_combination_eaqeccNe`, `theorem_3_subspace_eaqeccNe`, `remark_1_case_1`,
  `remark_1_case_2`, `theorem_4_symplectic_eaqeccNe`, `theorem_5_additive_eaqeccNe`,
  `corollary_1_linear_eaqeccNe` (shared `EAQECCNe` and `EAQECCNe.codeDim` in `Defs.lean`).

## Source notes

- Section 3.2 (Remark 1, line 416): the trivial stabilizer on `c` ebits is `{I}` (`⊥`), not `{ω I}`
  (which is not closed under multiplication).
-/

public section

namespace Papers.arxiv_2605_23119

section Helpers

private lemma exists_bilin_decomp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB_alt : B.IsAlt)
    (hB_nd : B.Nondegenerate) {S : Submodule K V} (hS_iso : S ≤ B.orthogonal S) :
    ∃ L : Submodule K V,
      L ≤ B.orthogonal S ∧ (B.restrict L).Nondegenerate ∧
      Disjoint S L ∧ S ⊔ L = B.orthogonal S := by
  let P := B.orthogonal S
  let Rsub : Submodule K P := S.comap P.subtype
  obtain ⟨Lsub, hcompl⟩ := Rsub.exists_isCompl
  let L : Submodule K V := Lsub.map P.subtype
  have hL_le : L ≤ P := fun _ hx ↦ by
    obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
    exact y.2
  have hdisj : Disjoint S L := by
    rw [Submodule.disjoint_def]
    intro x hxS hxL
    obtain ⟨⟨y, hyP⟩, hyL, rfl⟩ := Submodule.mem_map.mp hxL
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hcompl.disjoint _ hxS hyL)
  have hsup : S ⊔ L = P := by
    apply le_antisymm (sup_le hS_iso hL_le)
    intro x hxP
    have h1 : (⟨x, hxP⟩ : P) ∈ Rsub ⊔ Lsub := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    have hxy : x = (a : V) + b := (congrArg Subtype.val hab).symm
    exact hxy ▸ Submodule.add_mem _ (Submodule.mem_sup_left ha)
      (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨b, hb, rfl⟩))
  have horth_orth : B.orthogonal P = S := by
    refine (Submodule.eq_of_le_of_finrank_le
      (LinearMap.BilinForm.le_orthogonal_orthogonal hB_alt.isRefl) ?_).symm
    have h1 := LinearMap.BilinForm.finrank_add_finrank_orthogonal hB_alt.isRefl S
    have h2 := LinearMap.BilinForm.finrank_add_finrank_orthogonal hB_alt.isRefl P
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot hB_nd, inf_bot_eq, finrank_bot, add_zero] at h1 h2
    dsimp only [P] at h2 ⊢
    omega
  have hnd : (B.restrict L).Nondegenerate := by
    rw [LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal hB_alt.isRefl,
      Submodule.disjoint_def]
    intro x hxL hxL_orth
    have hxP_orth : x ∈ B.orthogonal P := by
      rw [← hsup, LinearMap.BilinForm.orthogonal, Submodule.orthogonalBilin_sup]
      exact ⟨hL_le hxL, hxL_orth⟩
    rw [horth_orth] at hxP_orth
    exact Submodule.disjoint_def.mp hdisj x hxP_orth hxL
  exact ⟨L, hL_le, hnd, hdisj, hsup⟩

private lemma exists_symplectic_basis_of_nondegenerate_alt {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hB_alt : B.IsAlt)
    {W : Submodule K V} (hW_nd : (B.restrict W).Nondegenerate) :
    ∃ (c : ℕ) (e f : Fin c → V),
      Module.finrank K W = 2 * c ∧
      (∀ i, e i ∈ W) ∧ (∀ i, f i ∈ W) ∧
      (∀ i j, B (e i) (f j) = if i = j then 1 else 0) ∧
      (∀ i j, B (e i) (e j) = 0) ∧
      (∀ i j, B (f i) (f j) = 0) ∧
      (∀ x ∈ W, ∃ a b : Fin c → K, x = ∑ i, (a i • e i + b i • f i)) ∧
      (∀ a b : Fin c → K, ∑ i, (a i • e i + b i • f i) = 0 → a = 0 ∧ b = 0) := by
  have halt : (B.restrict W).IsAlt := fun x ↦ hB_alt x.1
  obtain ⟨c, b, hb⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J halt hW_nd
  let e : Fin c → V := fun i ↦ (b (Sum.inr i) : V)
  let f : Fin c → V := fun i ↦ (b (Sum.inl i) : V)
  have hfin : Module.finrank K W = 2 * c := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hef : ∀ i j, B (e i) (f j) = if i = j then 1 else 0 := fun i j ↦ by
    have hij := congr_fun₂ hb (Sum.inr i) (Sum.inl j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply] at hij
    change B (e i) (f j) = _ at hij
    simpa [Matrix.J, Matrix.one_apply, eq_comm] using hij
  have hee : ∀ i j, B (e i) (e j) = 0 := fun i j ↦ by
    have hij := congr_fun₂ hb (Sum.inr i) (Sum.inr j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply] at hij
    change B (e i) (e j) = _ at hij
    simpa [Matrix.J] using hij
  have hff : ∀ i j, B (f i) (f j) = 0 := fun i j ↦ by
    have hij := congr_fun₂ hb (Sum.inl i) (Sum.inl j)
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply] at hij
    change B (f i) (f j) = _ at hij
    simpa [Matrix.J] using hij
  refine ⟨c, e, f, hfin, fun i ↦ (b (Sum.inr i)).2, fun i ↦ (b (Sum.inl i)).2, hef, hee, hff,
    fun x hx ↦ ?_, fun a b hab ↦ ?_⟩
  · refine ⟨fun i ↦ b.repr ⟨x, hx⟩ (Sum.inr i), fun i ↦ b.repr ⟨x, hx⟩ (Sum.inl i), ?_⟩
    have hsum := congrArg W.subtype (b.sum_repr ⟨x, hx⟩).symm
    change x = W.subtype (∑ u : Fin c ⊕ Fin c, b.repr ⟨x, hx⟩ u • b u) at hsum
    rw [map_sum, Fintype.sum_sum_type, add_comm, ← Finset.sum_add_distrib] at hsum
    simpa [map_smul, e, f] using hsum
  · refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
    · have h0 := congrArg (fun v ↦ B v (f j)) hab
      simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, hef, hff, mul_zero, add_zero, map_zero,
        LinearMap.zero_apply] at h0
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
        (fun h ↦ (h (Finset.mem_univ j)).elim)] at h0
      simpa using h0
    · have h0 := congrArg (fun v ↦ B (e j) v) hab
      simp only [map_sum, map_add, map_smul, smul_eq_mul, hee, hef, mul_zero, zero_add,
        map_zero] at h0
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim)] at h0
      simpa using h0

private noncomputable def traceSympForm (p : ℕ) [Fact p.Prime] (F J : Type*) [Field F]
    [Algebra (ZMod p) F] [Fintype J] :
    LinearMap.BilinForm (ZMod p) (SymplecticSpace F J) where
  toFun x :=
    { toFun := fun y ↦ traceSymplecticInner p x y
      map_add' := fun y₁ y₂ ↦ by
        rw [traceSymplecticInner_def, symplecticInner_add_right, map_add]; rfl
      map_smul' := fun c y ↦ by
        rw [traceSymplecticInner_def, ← algebraMap_smul F c y, symplecticInner_smul_right,
          ← Algebra.smul_def, map_smul, smul_eq_mul]; rfl }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [traceSymplecticInner_def, symplecticInner_add_left, map_add]; rfl
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
    rw [traceSymplecticInner_def, ← algebraMap_smul F c x, symplecticInner_smul_left,
      ← Algebra.smul_def, map_smul, smul_eq_mul]; rfl

private lemma traceSympForm_apply (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype J] (x y : SymplecticSpace F J) :
    traceSympForm p F J x y = traceSymplecticInner p x y := rfl

private lemma traceSympForm_isAlt (p : ℕ) [Fact p.Prime] (F J : Type*) [Field F]
    [Algebra (ZMod p) F] [Fintype J] :
    (traceSympForm p F J).IsAlt := fun x ↦ by
  change traceSymplecticInner p x x = 0
  simp [traceSymplecticInner_def]

private lemma traceSympForm_nondegenerate (p : ℕ) [Fact p.Prime] (F J : Type*) [Field F]
    [Finite F] [Algebra (ZMod p) F] [Fintype J] :
    (traceSympForm p F J).Nondegenerate := by
  have hsep : (traceSympForm p F J).SeparatingLeft := fun x hx ↦
    symplecticBilinForm_nondegenerate.1 x fun y ↦ by
      rw [symplecticBilinForm_apply]
      refine (traceForm_nondegenerate (ZMod p) F).1 (symplecticInner x y) fun c ↦ ?_
      rw [Algebra.traceForm_apply, mul_comm, ← symplecticInner_smul_right]
      exact hx (c • y)
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ (traceSympForm_isAlt p F J).isRefl x y (hy x)⟩

private lemma combined_subspace_gluing {R F JA JB : Type*} [Field R] [Field F] [Module R F]
    [Finite F] [Finite JA] [Finite JB]
    (BA : LinearMap.BilinForm R (SymplecticSpace F JA)) (hBA_alt : BA.IsAlt)
    (BB : LinearMap.BilinForm R (SymplecticSpace F JB)) (hBB_alt : BB.IsAlt)
    (BAB : LinearMap.BilinForm R (SymplecticSpace F (JA ⊕ JB))) (hBAB_alt : BAB.IsAlt)
    (h_ll : ∀ a₁ a₂, BAB (padSymplecticLeft a₁) (padSymplecticLeft a₂) = BA a₁ a₂)
    (h_rr : ∀ b₁ b₂, BAB (padSymplecticRight b₁) (padSymplecticRight b₂) = BB b₁ b₂)
    (h_lr : ∀ a b, BAB (padSymplecticLeft a) (padSymplecticRight b) = 0)
    (h_rl : ∀ b a, BAB (padSymplecticRight b) (padSymplecticLeft a) = 0)
    (S_I S_E : Submodule R (SymplecticSpace F JA))
    (hdisj_A : Disjoint S_I S_E)
    (hI_iso : S_I ≤ BA.orthogonal S_I)
    (hI_orth_E : ∀ a ∈ S_I, ∀ x ∈ S_E, BA a x = 0)
    {c : ℕ} (eA fA : Fin c → SymplecticSpace F JA)
    (heA_mem : ∀ i, eA i ∈ S_E) (hfA_mem : ∀ i, fA i ∈ S_E)
    (hefA : ∀ i j, BA (eA i) (fA j) = if i = j then 1 else 0)
    (heeA : ∀ i j, BA (eA i) (eA j) = 0) (hffA : ∀ i j, BA (fA i) (fA j) = 0)
    (hli_EA : ∀ a b : Fin c → R, ∑ i, (a i • eA i + b i • fA i) = 0 → a = 0 ∧ b = 0)
    (Sb L_b : Submodule R (SymplecticSpace F JB))
    (hb_iso : Sb ≤ BB.orthogonal Sb)
    (hLb_le : L_b ≤ BB.orthogonal Sb) (hdisj_B : Disjoint Sb L_b)
    (hsup_B : Sb ⊔ L_b = BB.orthogonal Sb)
    {kb : ℕ} (eB fB : Fin kb → SymplecticSpace F JB)
    (heB_mem : ∀ i, eB i ∈ L_b) (hfB_mem : ∀ i, fB i ∈ L_b)
    (hefB : ∀ i j, BB (eB i) (fB j) = if i = j then 1 else 0)
    (heeB : ∀ i j, BB (eB i) (eB j) = 0) (hffB : ∀ i j, BB (fB i) (fB j) = 0)
    (hspan_LB : ∀ x ∈ L_b, ∃ a b : Fin kb → R, x = ∑ i, (a i • eB i + b i • fB i))
    (hmatch : c ≤ kb) :
    ∃ S_joint : Submodule R (SymplecticSpace F (JA ⊕ JB)),
      S_joint ≤ BAB.orthogonal S_joint ∧
      Module.finrank R S_joint =
        Module.finrank R S_I + Module.finrank R Sb + kb + c ∧
      (∀ u ∈ BAB.orthogonal S_joint, u ∉ S_joint →
        let wA : SymplecticSpace F JA := (u.1 ∘ Sum.inl, u.2 ∘ Sum.inl)
        let wB : SymplecticSpace F JB := (u.1 ∘ Sum.inr, u.2 ∘ Sum.inr)
        (wB ∈ Sb ∧ (∀ x ∈ S_I, BA wA x = 0) ∧
          (∀ i : Fin c, BA wA (eA i) = 0 ∧ BA wA (fA i) = 0) ∧ wA ∉ S_I) ∨
        (wB ∉ Sb ∧ wB ∈ BB.orthogonal Sb ∧ wB ≠ 0 ∧ wA ≠ 0)) := by
  classical
  let embedA : SymplecticSpace F JA →ₗ[R] SymplecticSpace F (JA ⊕ JB) :=
    { toFun := padSymplecticLeft (J₂ := JB)
      map_add' := fun x y ↦ by ext u <;> rcases u with j | j <;> simp
      map_smul' := fun r x ↦ by ext u <;> rcases u with j | j <;> simp }
  let embedB : SymplecticSpace F JB →ₗ[R] SymplecticSpace F (JA ⊕ JB) :=
    { toFun := padSymplecticRight (J₁ := JA)
      map_add' := fun x y ↦ by ext u <;> rcases u with j | j <;> simp
      map_smul' := fun r x ↦ by ext u <;> rcases u with j | j <;> simp }
  let punctA : SymplecticSpace F (JA ⊕ JB) →ₗ[R] SymplecticSpace F JA :=
    { toFun := fun x ↦ (x.1 ∘ Sum.inl, x.2 ∘ Sum.inl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let unusedIdx : Fin (kb - c) → Fin kb := fun j ↦ ⟨c + j.1, by omega⟩
  let genPair : Fin c ⊕ Fin c → SymplecticSpace F (JA ⊕ JB) :=
    Sum.elim
      (fun i ↦ embedA (eA i) + embedB (fB (Fin.castLE hmatch i)))
      (fun i ↦ embedA (fA i) + embedB (eB (Fin.castLE hmatch i)))
  let unusedSpan : Submodule R (SymplecticSpace F JB) :=
    Submodule.span R (Set.range (fun j : Fin (kb - c) ↦ eB (unusedIdx j)))
  let Sb_ext : Submodule R (SymplecticSpace F JB) := Sb ⊔ unusedSpan
  let W_base : Submodule R (SymplecticSpace F (JA ⊕ JB)) :=
    S_I.map embedA ⊔ Sb_ext.map embedB
  let S_joint : Submodule R (SymplecticSpace F (JA ⊕ JB)) :=
    W_base ⊔ Submodule.span R (Set.range genPair)
  have hBAB_eval : ∀ a₁ a₂ b₁ b₂,
      BAB (embedA a₁ + embedB b₁) (embedA a₂ + embedB b₂) = BA a₁ a₂ + BB b₁ b₂ :=
    fun a₁ a₂ b₁ b₂ ↦ by
      change BAB (padSymplecticLeft a₁ + padSymplecticRight b₁)
        (padSymplecticLeft a₂ + padSymplecticRight b₂) = _
      simp only [map_add, LinearMap.add_apply, h_ll, h_lr, h_rl, h_rr]; ring
  have hSb_ext_iso : Sb_ext ≤ BB.orthogonal Sb_ext := by
    have hspan_iso : ∀ z ∈ unusedSpan, ∀ w ∈ unusedSpan, BB z w = 0 := fun z hz w hw ↦
      BB.apply_eq_zero_of_mem_span
        (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact heeB (unusedIdx i) (unusedIdx j)) hz hw
    have hcross : ∀ b₀ ∈ Sb, ∀ z ∈ unusedSpan, BB b₀ z = 0 := fun b₀ hb₀ z hz ↦
      BB.apply_eq_zero_of_mem_span
        (by rintro u hu _ ⟨i, rfl⟩
            exact LinearMap.BilinForm.mem_orthogonal_iff.mp (hLb_le (heB_mem (unusedIdx i))) u hu)
        (Submodule.subset_span hb₀) hz
    intro y hy x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    simp only [map_add, LinearMap.add_apply]
    rw [LinearMap.BilinForm.mem_orthogonal_iff.mp (hb_iso hy₁) x₁ hx₁,
      hcross x₁ hx₁ y₂ hy₂, hBB_alt.isRefl.eq_zero (hcross y₁ hy₁ x₂ hx₂),
      hspan_iso x₂ hx₂ y₂ hy₂, add_zero, add_zero]
  have hW_base_iso : W_base ≤ BAB.orthogonal W_base := by
    intro y hy x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a₁, ha₁, rfl⟩ := Submodule.mem_map.mp hx₁
    obtain ⟨b₁, hb₁, rfl⟩ := Submodule.mem_map.mp hx₂
    obtain ⟨a₂, ha₂, rfl⟩ := Submodule.mem_map.mp hy₁
    obtain ⟨b₂, hb₂, rfl⟩ := Submodule.mem_map.mp hy₂
    rw [hBAB_eval, LinearMap.BilinForm.mem_orthogonal_iff.mp (hI_iso ha₂) a₁ ha₁,
      LinearMap.BilinForm.mem_orthogonal_iff.mp (hSb_ext_iso hb₂) b₁ hb₁, add_zero]
  have hgenPair_orth_W : ∀ w ∈ W_base, ∀ u : Fin c ⊕ Fin c, BAB w (genPair u) = 0 := by
    intro w hw u
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hw₁
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hw₂
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.mp hb
    rcases u with i | i
    · rw [show genPair (Sum.inl i) = embedA (eA i) + embedB (fB (Fin.castLE hmatch i)) from rfl,
        hBAB_eval, hI_orth_E a ha (eA i) (heA_mem i), map_add, LinearMap.add_apply,
        LinearMap.BilinForm.mem_orthogonal_iff.mp (hLb_le (hfB_mem (Fin.castLE hmatch i))) b₁ hb₁,
        BB.apply_eq_zero_of_mem_span (by
          rintro _ ⟨j, rfl⟩ _ hz; rw [Set.mem_singleton_iff.mp hz, hefB]
          have hne : unusedIdx j ≠ Fin.castLE hmatch i := fun h ↦ by
            have hval := congrArg (Fin.val : Fin kb → ℕ) h; dsimp [unusedIdx] at hval; omega
          simp [hne]) hb₂ (Submodule.mem_span_singleton_self _),
        add_zero, zero_add]
    · rw [show genPair (Sum.inr i) = embedA (fA i) + embedB (eB (Fin.castLE hmatch i)) from rfl,
        hBAB_eval, hI_orth_E a ha (fA i) (hfA_mem i), map_add, LinearMap.add_apply,
        LinearMap.BilinForm.mem_orthogonal_iff.mp (hLb_le (heB_mem (Fin.castLE hmatch i))) b₁ hb₁,
        BB.apply_eq_zero_of_mem_span (by
          rintro _ ⟨j, rfl⟩ _ hz; rw [Set.mem_singleton_iff.mp hz]
          exact heeB (unusedIdx j) (Fin.castLE hmatch i)) hb₂ (Submodule.mem_span_singleton_self _),
        add_zero, zero_add]
  have hgenPair_orth_pair :
      ∀ u v : Fin c ⊕ Fin c, BAB (genPair u) (genPair v) = 0 := by
    intro u v
    rcases u with i | i <;> rcases v with j | j <;> simp only [genPair, Sum.elim_inl, Sum.elim_inr]
    · rw [hBAB_eval, heeA i j, hffB _ _, add_zero]
    · rw [hBAB_eval, hefA i j, ← hBB_alt.neg_eq, hefB (Fin.castLE hmatch j) (Fin.castLE hmatch i)]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : Fin.castLE hmatch j ≠ Fin.castLE hmatch i := fun h ↦
          hij (Fin.ext (congrArg (Fin.val : Fin kb → ℕ) h).symm)
        simp [hij, hij']
    · rw [hBAB_eval, ← hBA_alt.neg_eq, hefA j i, hefB (Fin.castLE hmatch i) (Fin.castLE hmatch j)]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : Fin.castLE hmatch i ≠ Fin.castLE hmatch j := fun h ↦
          hij (Fin.ext (congrArg (Fin.val : Fin kb → ℕ) h))
        simp [hij, hij', eq_comm]
    · rw [hBAB_eval, hffA i j, heeB _ _, add_zero]
  have hSjoint_iso : S_joint ≤ BAB.orthogonal S_joint := by
    have hspan_iso : ∀ z ∈ Submodule.span R (Set.range genPair),
        ∀ w ∈ Submodule.span R (Set.range genPair), BAB z w = 0 := fun z hz w hw ↦
      BAB.apply_eq_zero_of_mem_span
        (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact hgenPair_orth_pair u v) hz hw
    have hcross : ∀ w₀ ∈ W_base, ∀ z ∈ Submodule.span R (Set.range genPair),
        BAB w₀ z = 0 := fun w₀ hw₀ z hz ↦
      BAB.apply_eq_zero_of_mem_span
        (by rintro u hu _ ⟨v, rfl⟩; exact hgenPair_orth_W u hu v) (Submodule.subset_span hw₀) hz
    intro y hy x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    simp only [map_add, LinearMap.add_apply]
    rw [LinearMap.BilinForm.mem_orthogonal_iff.mp (hW_base_iso hy₁) x₁ hx₁,
      hcross x₁ hx₁ y₂ hy₂, hBAB_alt.isRefl.eq_zero (hcross y₁ hy₁ x₂ hx₂),
      hspan_iso x₂ hx₂ y₂ hy₂, add_zero, add_zero]
  have heB_unused_li : LinearIndependent R (fun j : Fin (kb - c) ↦ eB (unusedIdx j)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg k
    have h0 := congrArg (fun v ↦ BB v (fB (unusedIdx k))) hg
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hefB, map_zero, LinearMap.zero_apply] at h0
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
      have hne : unusedIdx j ≠ unusedIdx k := fun h ↦ hjk (Fin.ext (by
        have hval := congrArg (Fin.val : Fin kb → ℕ) h
        dsimp [unusedIdx] at hval; omega))
      simp [hne]) (fun h ↦ (h (Finset.mem_univ k)).elim)] at h0
    simpa using h0
  have hdisj_Sb_unused : Disjoint Sb unusedSpan :=
    hdisj_B.mono_right (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact heB_mem (unusedIdx j)))
  have hdim_Sb_ext : Module.finrank R Sb_ext = Module.finrank R Sb + (kb - c) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Sb unusedSpan
    rw [disjoint_iff.mp hdisj_Sb_unused, finrank_bot, add_zero,
      finrank_span_eq_card heB_unused_li, Fintype.card_fin] at hadd
    exact hadd
  have hembedA_inj : Function.Injective embedA := fun _ _ h ↦ Prod.ext
    (funext fun j ↦ congrFun (congrArg Prod.fst h) (Sum.inl j))
    (funext fun j ↦ congrFun (congrArg Prod.snd h) (Sum.inl j))
  have hembedB_inj : Function.Injective embedB := fun _ _ h ↦ Prod.ext
    (funext fun j ↦ congrFun (congrArg Prod.fst h) (Sum.inr j))
    (funext fun j ↦ congrFun (congrArg Prod.snd h) (Sum.inr j))
  have hdisj_W : Disjoint (S_I.map embedA) (Sb_ext.map embedB) := by
    rw [Submodule.disjoint_def]
    intro z hz₁ hz₂
    obtain ⟨a, _, rfl⟩ := Submodule.mem_map.mp hz₁
    obtain ⟨b, _, heq⟩ := Submodule.mem_map.mp hz₂
    ext (j | j)
    · exact (congrFun (congrArg Prod.fst heq) (Sum.inl j)).symm
    · rfl
    · exact (congrFun (congrArg Prod.snd heq) (Sum.inl j)).symm
    · rfl
  have hdim_W : Module.finrank R W_base =
      Module.finrank R S_I + Module.finrank R Sb + (kb - c) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S_I.map embedA) (Sb_ext.map embedB)
    rw [disjoint_iff.mp hdisj_W, finrank_bot, add_zero,
      (S_I.equivMapOfInjective embedA hembedA_inj).finrank_eq.symm,
      (Sb_ext.equivMapOfInjective embedB hembedB_inj).finrank_eq.symm, hdim_Sb_ext] at hadd
    change Module.finrank R W_base = _ at hadd; omega
  have hpunct_sum : ∀ g : Fin c ⊕ Fin c → R,
      punctA (∑ u : Fin c ⊕ Fin c, g u • genPair u) =
        ∑ i : Fin c, (g (Sum.inl i) • eA i + g (Sum.inr i) • fA i) := fun g ↦ by
    rw [map_sum]; simp_rw [map_smul]; rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hl : punctA (genPair (Sum.inl i)) = eA i := by
        ext j <;> simp [punctA, genPair, embedA, embedB]
      have hr : punctA (genPair (Sum.inr i)) = fA i := by
        ext j <;> simp [punctA, genPair, embedA, embedB]
      rw [hl, hr]
  have hgenPair_li : LinearIndependent R genPair := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hpunct := congrArg punctA hg; rw [hpunct_sum, map_zero] at hpunct
    have hab := hli_EA (fun i ↦ g (Sum.inl i)) (fun i ↦ g (Sum.inr i)) hpunct
    rintro (i | i) <;> [exact congrFun hab.1 i; exact congrFun hab.2 i]
  have hdisj_W_pair : Disjoint W_base (Submodule.span R (Set.range genPair)) := by
    rw [Submodule.disjoint_def]; intro z hz₁ hz₂
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hz₁
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hw₁
    obtain ⟨b, _, rfl⟩ := Submodule.mem_map.mp hw₂
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hz₂
    have hpunct := congrArg punctA hg
    have hpA : punctA (embedA a) = a := by ext j <;> rfl
    have hpB : punctA (embedB b) = 0 := by ext j <;> rfl
    rw [hpunct_sum, map_add, hpA, hpB, add_zero] at hpunct
    have ha_SE : a ∈ S_E := hpunct ▸ S_E.sum_mem fun i _ ↦
      S_E.add_mem (S_E.smul_mem _ (heA_mem i)) (S_E.smul_mem _ (hfA_mem i))
    rw [Submodule.disjoint_def.mp hdisj_A a ha ha_SE] at hpunct
    have hab := hli_EA (fun i ↦ g (Sum.inl i)) (fun i ↦ g (Sum.inr i)) hpunct
    have hg0 : ∀ u : Fin c ⊕ Fin c, g u = 0 := fun u ↦ by
      rcases u with i | i <;> [exact congrFun hab.1 i; exact congrFun hab.2 i]
    rw [← hg]; simp [hg0]
  have hdim_joint : Module.finrank R S_joint =
      Module.finrank R S_I + Module.finrank R Sb + kb + c := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W_base
      (Submodule.span R (Set.range genPair))
    rw [disjoint_iff.mp hdisj_W_pair, finrank_bot, add_zero, hdim_W,
      finrank_span_eq_card hgenPair_li, Fintype.card_sum, Fintype.card_fin] at hadd
    change Module.finrank R S_joint = _ at hadd; omega
  refine ⟨S_joint, hSjoint_iso, hdim_joint, fun u hu hu_not ↦ ?_⟩
  let wA : SymplecticSpace F JA := (u.1 ∘ Sum.inl, u.2 ∘ Sum.inl)
  let wB : SymplecticSpace F JB := (u.1 ∘ Sum.inr, u.2 ∘ Sum.inr)
  have hu_decomp : u = embedA wA + embedB wB := by
    ext v <;> rcases v with j | j <;> simp [wA, wB, embedA, embedB]
  have hsplit_eval : ∀ xA xB, BAB (embedA xA + embedB xB) u = BA xA wA + BB xB wB :=
    fun xA xB ↦ by rw [hu_decomp, hBAB_eval]
  have hwA_orth_I : ∀ x ∈ S_I, BA wA x = 0 := fun x hx ↦ by
    have h0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hu (embedA x)
      (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨x, hx, rfl⟩))
    rw [← add_zero (embedA x), ← map_zero embedB, hsplit_eval, map_zero,
      LinearMap.zero_apply, add_zero] at h0
    exact hBA_alt.isRefl.eq_zero h0
  have hwB_orth_Sb : wB ∈ BB.orthogonal Sb := fun y hy ↦ by
    have h0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hu (embedB y)
      (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨y, Submodule.mem_sup_left hy, rfl⟩))
    rwa [← zero_add (embedB y), ← map_zero embedA, hsplit_eval, map_zero,
      LinearMap.zero_apply, zero_add] at h0
  have hwB_orth_unused : ∀ j : Fin (kb - c), BB (eB (unusedIdx j)) wB = 0 := fun j ↦ by
    have h0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hu (embedB (eB (unusedIdx j)))
      (Submodule.mem_sup_left (Submodule.mem_sup_right
        ⟨eB (unusedIdx j), Submodule.mem_sup_right
          (Submodule.subset_span (Set.mem_range.mpr ⟨j, rfl⟩)), rfl⟩))
    rwa [← zero_add (embedB _), ← map_zero embedA, hsplit_eval, map_zero,
      LinearMap.zero_apply, zero_add] at h0
  have hpair_inl : ∀ i : Fin c, BA (eA i) wA + BB (fB (Fin.castLE hmatch i)) wB = 0 := fun i ↦ by
    have h0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hu (genPair (Sum.inl i))
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl i, rfl⟩)))
    rwa [show genPair (Sum.inl i) = embedA (eA i) + embedB (fB (Fin.castLE hmatch i)) from rfl,
      hsplit_eval] at h0
  have hpair_inr : ∀ i : Fin c, BA (fA i) wA + BB (eB (Fin.castLE hmatch i)) wB = 0 := fun i ↦ by
    have h0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hu (genPair (Sum.inr i))
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr i, rfl⟩)))
    rwa [show genPair (Sum.inr i) = embedA (fA i) + embedB (eB (Fin.castLE hmatch i)) from rfl,
      hsplit_eval] at h0
  by_cases hwB_Sb : wB ∈ Sb
  · left
    refine ⟨hwB_Sb, hwA_orth_I, fun i ↦ ?_, fun hwA_I ↦ ?_⟩
    · have hf0 : BB (fB (Fin.castLE hmatch i)) wB = 0 := hBB_alt.isRefl.eq_zero
        (LinearMap.BilinForm.mem_orthogonal_iff.mp (hLb_le (hfB_mem _)) wB hwB_Sb)
      have he0 : BB (eB (Fin.castLE hmatch i)) wB = 0 := hBB_alt.isRefl.eq_zero
        (LinearMap.BilinForm.mem_orthogonal_iff.mp (hLb_le (heB_mem _)) wB hwB_Sb)
      have h1 := hpair_inl i; have h2 := hpair_inr i
      rw [hf0, add_zero] at h1; rw [he0, add_zero] at h2
      exact ⟨hBA_alt.isRefl.eq_zero h1, hBA_alt.isRefl.eq_zero h2⟩
    · apply hu_not; rw [hu_decomp]
      exact Submodule.mem_sup_left (Submodule.add_mem _
        (Submodule.mem_sup_left ⟨wA, hwA_I, rfl⟩)
        (Submodule.mem_sup_right ⟨wB, Submodule.mem_sup_left hwB_Sb, rfl⟩))
  · right
    refine ⟨hwB_Sb, hwB_orth_Sb, fun (h0 : wB = 0) ↦ hwB_Sb (h0.symm ▸ Sb.zero_mem),
      fun (hwA0 : wA = 0) ↦ hu_not ?_⟩
    have hwB_in : wB ∈ Sb ⊔ L_b := by rwa [hsup_B]
    obtain ⟨b₀, hb₀, l₀, hl₀, hbl_eq⟩ := Submodule.mem_sup.mp hwB_in
    obtain ⟨a, b, hl₀_eq⟩ := hspan_LB l₀ hl₀
    have hlin_e : ∀ j : Fin kb, BB (eB j) wB = b j := fun j ↦ by
      rw [← hbl_eq, hl₀_eq, map_add,
        hBB_alt.isRefl.eq_zero (LinearMap.BilinForm.mem_orthogonal_iff.mp (hLb_le (heB_mem j)) b₀
          hb₀), zero_add]
      simp only [map_sum, map_add, map_smul, smul_eq_mul, heeB, hefB, mul_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hlin_f : ∀ j : Fin kb, BB (fB j) wB = -a j := fun j ↦ by
      rw [← hbl_eq, hl₀_eq, map_add,
        hBB_alt.isRefl.eq_zero (LinearMap.BilinForm.mem_orthogonal_iff.mp (hLb_le (hfB_mem j)) b₀
          hb₀), zero_add]
      simp only [map_sum, map_add, map_smul, smul_eq_mul, hffB, mul_zero, add_zero]
      have hswap : ∀ i : Fin kb, BB (fB j) (eB i) = -(if i = j then 1 else 0) := fun i ↦ by
        rw [← hBB_alt.neg_eq, hefB]
      simp_rw [hswap]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hb_zero : ∀ j : Fin kb, b j = 0 := fun j ↦ by
      by_cases hj : c ≤ j.1
      · have heq : unusedIdx ⟨j.1 - c, by omega⟩ = j := Fin.ext (by dsimp [unusedIdx]; omega)
        have h0 := hwB_orth_unused ⟨j.1 - c, by omega⟩; rwa [heq, hlin_e j] at h0
      · push Not at hj
        let i : Fin c := ⟨j.1, hj⟩
        have hij : Fin.castLE hmatch i = j := Fin.ext rfl
        have h0 := hpair_inr i
        rwa [hwA0, map_zero, zero_add, hij, hlin_e j] at h0
    have ha_zero_lt : ∀ j : Fin kb, j.1 < c → a j = 0 := fun j hj ↦ by
      let i : Fin c := ⟨j.1, hj⟩
      have hij : Fin.castLE hmatch i = j := Fin.ext rfl
      have h0 := hpair_inl i
      rw [hwA0, map_zero, zero_add, hij, hlin_f j] at h0
      exact neg_eq_zero.mp h0
    have hwB_Sb_ext : wB ∈ Sb_ext := by
      rw [← hbl_eq, hl₀_eq]
      refine Submodule.add_mem _ (Submodule.mem_sup_left hb₀)
        (Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ ↦ ?_))
      rw [hb_zero j, zero_smul, add_zero]
      by_cases hj : c ≤ j.1
      · have heq : unusedIdx ⟨j.1 - c, by omega⟩ = j := Fin.ext (by dsimp [unusedIdx]; omega)
        have hmem : eB (unusedIdx ⟨j.1 - c, by omega⟩) ∈ unusedSpan :=
          Submodule.subset_span (Set.mem_range.mpr ⟨⟨j.1 - c, by omega⟩, rfl⟩)
        rw [← heq]
        exact Submodule.smul_mem _ _ hmem
      · push Not at hj; rw [ha_zero_lt j hj, zero_smul]; exact Submodule.zero_mem _
    rw [hu_decomp, hwA0, map_zero, zero_add]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨wB, hwB_Sb_ext, rfl⟩)

end Helpers

section CombinationFormalism

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

theorem isMatchingSubgroup_of_properlyMatching {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {𝒮 : Subgroup (Matrix.quditPauliGroup α β JA)}
    {𝒮b : Subgroup (Matrix.quditPauliGroup α β JB)}
    (h : IsProperlyMatchingSubgroup hαβ 𝒮 𝒮b) :
    IsMatchingSubgroup hαβ 𝒮 𝒮b := by
  obtain ⟨S, l, c, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨S, l, c, c, h1, h2, h3, h4, h5, h6, le_rfl⟩

/-- Cardinality `|𝒮| = q^m` of any scalar-free Pauli subgroup `𝒮` projecting onto an
`m`-dimensional `F`-subspace `S ≤ SymplecticSpace F J`. -/
theorem card_pauliSubgroup_of_pauliTau_eq {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β J))
    (hfree : Disjoint 𝒮 (Subgroup.center (Matrix.quditPauliGroup α β J)))
    (S : Submodule F (SymplecticSpace F J))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)))
    {m : ℕ} (hm_dim : Module.finrank F S = m) :
    Nat.card 𝒮 = Nat.card F ^ m := by
  have hmem : ∀ U : 𝒮, pauliTau hαβ U.1 ∈ S := fun U ↦ by
    rw [← SetLike.mem_coe, ← hS]
    exact ⟨U.1, U.2, rfl⟩
  let f : 𝒮 → S := fun U ↦ ⟨pauliTau hαβ U.1, hmem U⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun U V hUV ↦ ?_, fun x ↦ ?_⟩
    · have h0 : pauliTau hαβ (U.1 * V.1⁻¹) = 0 := by
        have hUV' : pauliTau hαβ U.1 = pauliTau hαβ V.1 := congrArg Subtype.val hUV
        rw [pauliTau_mul, pauliTau_inv, hUV', add_neg_cancel]
      have h1 : U.1 * V.1⁻¹ = 1 :=
        Subgroup.disjoint_def.mp hfree (𝒮.mul_mem U.2 (𝒮.inv_mem V.2))
          ((pauliTau_eq_zero_iff_mem_center hαβ _).mp h0)
      exact Subtype.ext (mul_inv_eq_one.mp h1)
    · have hx : (x : SymplecticSpace F J) ∈
          pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) := by
        rw [hS]; exact x.2
      obtain ⟨U, hU, hUx⟩ := hx
      exact ⟨⟨U, hU⟩, Subtype.ext hUx⟩
  let b := Module.finBasis F S
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_congr b.equivFun.toEquiv,
    hm_dim, Nat.card_fun, Nat.card_fin]

/-- Subspace criterion for `IsMatchingSubgroup`: when `pauliTau hαβ '' 𝒮b` is an `F`-subspace
`Sb` with `dim_F Sb + k_b = m` and `c ≤ k_b`, `(𝒮, 𝒮b)` is a matching subgroup. -/
theorem isMatchingSubgroup_of_subspace {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {𝒮 : Subgroup (Matrix.quditPauliGroup α β JA)}
    (S : Submodule F (SymplecticSpace F JA))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β JA)) =
      (S : Set (SymplecticSpace F JA)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c)
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB))
    (Sb : Submodule F (SymplecticSpace F JB))
    (hSb : pauliTau hαβ '' (𝒮b : Set (Matrix.quditPauliGroup α β JB)) =
      (Sb : Set (SymplecticSpace F JB)))
    (hb_comm : ∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V)
    (hb_free : Disjoint 𝒮b (Subgroup.center (Matrix.quditPauliGroup α β JB)))
    {kb : ℕ} (hdimSb : Module.finrank F Sb + kb = Fintype.card JB)
    (hmatch : c ≤ kb) :
    IsMatchingSubgroup hαβ 𝒮 𝒮b := by
  have hcard : Nat.card 𝒮b * Nat.card F ^ kb = Nat.card F ^ Fintype.card JB := by
    rw [card_pauliSubgroup_of_pauliTau_eq hαβ 𝒮b hb_free Sb hSb rfl, ← pow_add, hdimSb]
  exact ⟨S, l, c, kb, hS, hl, hdimS, hb_comm, hb_free, hcard, hmatch⟩

/-- Subspace criterion for `IsProperlyMatchingSubgroup`: when `pauliTau hαβ '' 𝒮b` is an
`F`-subspace `Sb` with `dim_F Sb + c = m`, `(𝒮, 𝒮b)` is a properly matching subgroup. -/
theorem isProperlyMatchingSubgroup_of_subspace {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {𝒮 : Subgroup (Matrix.quditPauliGroup α β JA)}
    (S : Submodule F (SymplecticSpace F JA))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β JA)) =
      (S : Set (SymplecticSpace F JA)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c)
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB))
    (Sb : Submodule F (SymplecticSpace F JB))
    (hSb : pauliTau hαβ '' (𝒮b : Set (Matrix.quditPauliGroup α β JB)) =
      (Sb : Set (SymplecticSpace F JB)))
    (hb_comm : ∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V)
    (hb_free : Disjoint 𝒮b (Subgroup.center (Matrix.quditPauliGroup α β JB)))
    (hdimSb : Module.finrank F Sb + c = Fintype.card JB) :
    IsProperlyMatchingSubgroup hαβ 𝒮 𝒮b := by
  have hcard : Nat.card 𝒮b * Nat.card F ^ c = Nat.card F ^ Fintype.card JB := by
    rw [card_pauliSubgroup_of_pauliTau_eq hαβ 𝒮b hb_free Sb hSb rfl, ← pow_add, hdimSb]
  exact ⟨S, l, c, hS, hl, hdimS, hb_comm, hb_free, hcard⟩

/-- Dimension `dim_ℂ 𝒬(𝒮_joint) = q^k` (`k = n - c - l`) of the combined stabilizer code space
for any `EAQECCNe`. -/
theorem EAQECCNe.finrank_joint_stabilizerCodeSpace {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB] {hαβ : FiniteField.IsTraceDualBasis p α β}
    (Q : EAQECCNe hαβ JA JB) :
    Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = Nat.card F ^ Q.codeDim := by
  have hk : Q.numEbits + Q.aliceIsotropicDim ≤ Fintype.card JA := by
    have hsum := finrank_add_finrank_symplecticDual Q.aliceSubspace
    have hrad : Module.finrank F (symplecticRadical Q.aliceSubspace) ≤
        Module.finrank F (symplecticDual Q.aliceSubspace) :=
      Submodule.finrank_mono (symplecticRadical_def Q.aliceSubspace ▸ inf_le_right)
    have hiso := Q.alice_isotropic_finrank
    have halice := Q.alice_finrank
    omega
  have hm_le : Q.aliceIsotropicDim + Fintype.card JB + Q.numEbits ≤ Fintype.card (JA ⊕ JB) := by
    rw [Fintype.card_sum]; omega
  obtain ⟨_, hfin, _, _⟩ := theorem_1_stabilizer_code hαβ Q.jointStabilizer
    Q.joint_abelian Q.joint_scalarFree Q.joint_card hm_le
  rw [hfin, Fintype.card_sum]
  congr 1
  change Fintype.card JA + Fintype.card JB -
      (Q.aliceIsotropicDim + Fintype.card JB + Q.numEbits) =
    Fintype.card JA - Q.numEbits - Q.aliceIsotropicDim
  omega

/-- Lower bound `min d_{ea} (d_b + 1) ≤ d_joint` on the joint stabilizer distance of any
`EAQECCNe` with positive code dimension `k ≥ 1`. -/
theorem EAQECCNe.min_le_joint_stabilizerDistance {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB] {hαβ : FiniteField.IsTraceDualBasis p α β}
    (Q : EAQECCNe hαβ JA JB)
    (hk : Q.numEbits + Q.aliceIsotropicDim < Fintype.card JA) :
    min (eaStabilizerDistance hαβ Q.aliceStabilizer)
      (stabilizerDistance hαβ Q.bobStabilizer + 1) ≤
      stabilizerDistance hαβ Q.jointStabilizer := by
  have hlt : Q.aliceIsotropicDim + Fintype.card JB + Q.numEbits < Fintype.card (JA ⊕ JB) := by
    rw [Fintype.card_sum]; omega
  obtain ⟨U, hU_cent, hU_not, hU_eq⟩ := Nat.sInf_mem
    (logicalErrorWeights_nonempty_of_card_lt hαβ Q.jointStabilizer Q.joint_abelian
      Q.joint_scalarFree Q.joint_card hlt)
  have hdist : stabilizerDistance hαβ Q.jointStabilizer = pauliWeight hαβ U := by
    rw [stabilizerDistance_def]
    exact hU_eq.symm
  rw [hdist]
  exact Q.joint_distance_bound U hU_cent hU_not

private lemma pauliWeight_split {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB] (hαβ : FiniteField.IsTraceDualBasis p α β)
    (U : Matrix.quditPauliGroup α β (JA ⊕ JB)) :
    pauliWeight hαβ U =
      symplecticWeight ((pauliTau hαβ U).1 ∘ Sum.inl, (pauliTau hαβ U).2 ∘ Sum.inl) +
        symplecticWeight ((pauliTau hαβ U).1 ∘ Sum.inr, (pauliTau hαβ U).2 ∘ Sum.inr) := by
  classical
  simp only [pauliWeight_def, symplecticWeight_def, Finset.card_filter, Fintype.sum_sum_type]
  congr 1

private lemma eaDist_le_of_dual {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB] (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β JA)) (S : Submodule F (SymplecticSpace F JA))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β JA)) =
      (S : Set (SymplecticSpace F JA)))
    (htau_AI : pauliTau hαβ '' ((𝒮 ⊓ pauliCentralizer 𝒮 :
      Subgroup (Matrix.quditPauliGroup α β JA)) : Set (Matrix.quditPauliGroup α β JA)) =
      (symplecticRadical S : Set (SymplecticSpace F JA)))
    {U : Matrix.quditPauliGroup α β (JA ⊕ JB)}
    (hwA_dual : ((pauliTau hαβ U).1 ∘ Sum.inl, (pauliTau hαβ U).2 ∘ Sum.inl) ∈ symplecticDual S)
    (hwA_notI : ((pauliTau hαβ U).1 ∘ Sum.inl, (pauliTau hαβ U).2 ∘ Sum.inl) ∉
      symplecticRadical S) :
    eaStabilizerDistance hαβ 𝒮 ≤ pauliWeight hαβ U := by
  let wA : SymplecticSpace F JA := ((pauliTau hαβ U).1 ∘ Sum.inl, (pauliTau hαβ U).2 ∘ Sum.inl)
  let UA : Matrix.quditPauliGroup α β JA := pauliLiftGroupElem (α := α) (β := β) wA
  have hUA_tau : pauliTau hαβ UA = wA := pauliTau_pauliLiftGroupElem hαβ wA
  have hUA_cent : UA ∈ pauliCentralizer 𝒮 := by
    rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S hS, hUA_tau]; exact hwA_dual
  have hUA_not : pauliTau hαβ UA ∉
      pauliTau hαβ '' ((𝒮 ⊓ pauliCentralizer 𝒮 : Subgroup (Matrix.quditPauliGroup α β JA)) :
        Set (Matrix.quditPauliGroup α β JA)) := by rw [htau_AI, hUA_tau]; exact hwA_notI
  have hle_A : eaStabilizerDistance hαβ 𝒮 ≤ symplecticWeight wA := by
    have := eaStabilizerDistance_le_of_mem hαβ 𝒮 hUA_cent hUA_not
    rwa [pauliWeight_def, hUA_tau] at this
  have hwt := pauliWeight_split hαβ U
  dsimp only [wA] at hle_A
  omega

private lemma bobDist_succ_le_of_orth {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB] (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB))
    {U : Matrix.quditPauliGroup α β (JA ⊕ JB)}
    (hwB_orth : ∀ V ∈ 𝒮b,
      traceSymplecticInner p ((pauliTau hαβ U).1 ∘ Sum.inr, (pauliTau hαβ U).2 ∘ Sum.inr)
        (pauliTau hαβ V) = 0)
    (hwB_not : ((pauliTau hαβ U).1 ∘ Sum.inr, (pauliTau hαβ U).2 ∘ Sum.inr) ∉
      pauliTau hαβ '' (𝒮b : Set (Matrix.quditPauliGroup α β JB)))
    (hwB_ne : ((pauliTau hαβ U).1 ∘ Sum.inr, (pauliTau hαβ U).2 ∘ Sum.inr) ≠ 0)
    (hwA_ne : ((pauliTau hαβ U).1 ∘ Sum.inl, (pauliTau hαβ U).2 ∘ Sum.inl) ≠ 0) :
    ¬ ((pauliTau hαβ U).1 ∘ Sum.inr = 0 ∧ (pauliTau hαβ U).2 ∘ Sum.inr = 0) ∧
      stabilizerDistance hαβ 𝒮b + 1 ≤ pauliWeight hαβ U := by
  let wA : SymplecticSpace F JA := ((pauliTau hαβ U).1 ∘ Sum.inl, (pauliTau hαβ U).2 ∘ Sum.inl)
  let wB : SymplecticSpace F JB := ((pauliTau hαβ U).1 ∘ Sum.inr, (pauliTau hαβ U).2 ∘ Sum.inr)
  let UB : Matrix.quditPauliGroup α β JB := pauliLiftGroupElem (α := α) (β := β) wB
  have hUB_tau : pauliTau hαβ UB = wB := pauliTau_pauliLiftGroupElem hαβ wB
  have hUB_cent : UB ∈ pauliCentralizer 𝒮b := by
    rw [mem_pauliCentralizer_iff hαβ]; intro V hV; rw [hUB_tau]; exact hwB_orth V hV
  have hUB_not : pauliTau hαβ UB ∉
      pauliTau hαβ '' (𝒮b : Set (Matrix.quditPauliGroup α β JB)) := by
    rw [hUB_tau]; exact hwB_not
  have hle_B : stabilizerDistance hαβ 𝒮b ≤ symplecticWeight wB := by
    have := stabilizerDistance_le_of_mem hαβ 𝒮b hUB_cent hUB_not
    rwa [pauliWeight_def, hUB_tau] at this
  have hwtA_pos : 1 ≤ symplecticWeight wA := by
    by_contra! h0; exact hwA_ne ((symplecticWeight_eq_zero_iff wA).mp (by omega))
  have hwt := pauliWeight_split hαβ U
  dsimp only [wA, wB] at hle_B hwtA_pos
  exact ⟨fun ⟨h1, h2⟩ ↦ hwB_ne (Prod.ext h1 h2), by omega⟩

/-- **Main Theorem: $q$-ary Combination EAQECC-Ne** (`arXiv:2605.23119v1`, Theorem 3):
given Alice's EA-stabilizer `𝒮` (`dim S_I = l`, `dim S_E = 2c`) and an arbitrary Abelian
scalar-free Bob stabilizer `𝒮^b` over `𝔽_q` (`q = p^r`) of cardinality `q^{m - k_b}` with
`k_b ≥ c`, there exists an `EAQECCNe` combination code `𝒬_c^{ea} = [[n, k, d_{ea}; c]]_q +
[[m, k_b, d_b]]_q` with `k = n - c - l`, `dim_ℂ 𝒬(𝒮_joint) = q^k`, and joint distance bound
`min d_{ea} (d_b + 1) ≤ d_joint`. -/
theorem theorem_3_combination_eaqeccNe {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β JA))
    (S : Submodule F (SymplecticSpace F JA))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β JA)) =
      (S : Set (SymplecticSpace F JA)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c)
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB))
    (hb_comm : ∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V)
    (hb_free : Disjoint 𝒮b (Subgroup.center (Matrix.quditPauliGroup α β JB)))
    {kb : ℕ} (hcard_b : Nat.card 𝒮b * Nat.card F ^ kb = Nat.card F ^ Fintype.card JB)
    (hmatch : c ≤ kb) :
    ∃ Q : EAQECCNe hαβ JA JB,
      Q.aliceStabilizer = 𝒮 ∧
      Q.bobStabilizer = 𝒮b ∧
      Q.aliceSubspace = S ∧
      Q.aliceIsotropicDim = l ∧
      Q.numEbits = c ∧
      Q.bobLogicalDim = kb ∧
      Q.codeDim = Fintype.card JA - c - l ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) =
        Nat.card F ^ (Fintype.card JA - c - l) ∧
      (c + l < Fintype.card JA →
        min (eaStabilizerDistance hαβ 𝒮) (stabilizerDistance hαβ 𝒮b + 1) ≤
          stabilizerDistance hαβ Q.jointStabilizer) := by
  classical
  let _ := Fintype.ofFinite F
  have : Finite (Matrix.quditPauliGroup α β JB) := finite_quditPauliGroup hαβ
  let _ := Fintype.ofFinite 𝒮b
  let r : ℕ := Module.finrank (ZMod p) F
  have hcard_F : Nat.card F = p ^ r := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_eq_fintype_card, ZMod.card p]
  have hF_gt1 : 1 < Nat.card F := Finite.one_lt_card
  have hkb_le : kb ≤ Fintype.card JB := (Nat.pow_le_pow_iff_right hF_gt1).mp (by
    calc Nat.card F ^ kb
        = 1 * Nat.card F ^ kb := (one_mul _).symm
      _ ≤ Nat.card 𝒮b * Nat.card F ^ kb := Nat.mul_le_mul_right _ Nat.card_pos
      _ = Nat.card F ^ Fintype.card JB := hcard_b)
  have hcard_b' : Nat.card 𝒮b = Nat.card F ^ (Fintype.card JB - kb) :=
    Nat.mul_right_cancel (pow_pos (by omega : 0 < Nat.card F) kb)
      (by rw [hcard_b, ← pow_add, Nat.sub_add_cancel hkb_le])
  obtain ⟨_, S_E, hSE_noniso, hdisj_A, hsup_A, htau_AI, _, _, _, _⟩ :=
    pauli_subgroup_decomp hαβ 𝒮 S hS
  have hdimSE : Module.finrank F S_E = 2 * c := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (symplecticRadical S) S_E
    rw [hsup_A, disjoint_iff.mp hdisj_A, finrank_bot, add_zero, hl, hdimS] at hadd; omega
  let S_I_z : Submodule (ZMod p) (SymplecticSpace F JA) :=
    (symplecticRadical S).restrictScalars (ZMod p)
  let S_E_z : Submodule (ZMod p) (SymplecticSpace F JA) := S_E.restrictScalars (ZMod p)
  have hdisj_Az : Disjoint S_I_z S_E_z := by
    rw [Submodule.disjoint_def]; intro x hx1 hx2; exact Submodule.disjoint_def.mp hdisj_A x hx1 hx2
  have hSE_nd : ((traceSympForm p F JA).restrict S_E_z).Nondegenerate := by
    rw [LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal
      (traceSympForm_isAlt p F JA).isRefl, Submodule.disjoint_def]
    intro x hxE hxE_orth
    refine Submodule.disjoint_def.mp hSE_noniso x hxE (mem_symplecticDual_iff.mpr fun y hy ↦ ?_)
    refine (traceForm_nondegenerate (ZMod p) F).1 (symplecticInner x y) fun d ↦ ?_
    rw [Algebra.traceForm_apply, mul_comm, ← symplecticInner_smul_right]
    exact (traceSympForm_isAlt p F JA).isRefl _ x
      ((LinearMap.BilinForm.mem_orthogonal_iff.mp hxE_orth) (d • y) (S_E.smul_mem d hy))
  obtain ⟨c_z, eA, fA, hdimSE_z, heA_mem, hfA_mem, hefA, heeA, hffA, hspan_EA_z, hli_EA_z⟩ :=
    exists_symplectic_basis_of_nondegenerate_alt (traceSympForm_isAlt p F JA) hSE_nd
  have hc_z_eq : c_z = r * c := by
    have hmul := (Module.finrank_mul_finrank (ZMod p) F S_E).symm
    change Module.finrank (ZMod p) S_E_z = r * Module.finrank F S_E at hmul
    rw [hdimSE_z, hdimSE, mul_left_comm] at hmul; omega
  let Sb_z : Submodule (ZMod p) (SymplecticSpace F JB) :=
    { carrier := pauliTau hαβ '' (𝒮b : Set (Matrix.quditPauliGroup α β JB))
      zero_mem' := ⟨1, 𝒮b.one_mem, pauliTau_one hαβ⟩
      add_mem' := by rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩; exact ⟨U * V, 𝒮b.mul_mem hU hV,
        pauliTau_mul hαβ U V⟩
      smul_mem' := by
        rintro d _ ⟨U, hU, rfl⟩; refine ⟨U ^ d.val, 𝒮b.pow_mem hU d.val, ?_⟩
        have hpow : ∀ n : ℕ, pauliTau hαβ (U ^ n) = n • pauliTau hαβ U := fun n ↦ by
          induction n with
          | zero => simp [pauliTau_one]
          | succ n ihn => rw [pow_succ, pauliTau_mul, ihn, succ_nsmul]
        rw [hpow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] }
  have hbij_Sb : Function.Bijective (fun U : 𝒮b ↦ (⟨pauliTau hαβ U.1, ⟨U.1, U.2,
    rfl⟩⟩ : Sb_z)) := by
    refine ⟨fun U V hUV ↦ ?_, fun ⟨_, U, hU, rfl⟩ ↦ ⟨⟨U, hU⟩, rfl⟩⟩
    have h0 : pauliTau hαβ (U.1 * V.1⁻¹) = 0 := by
      have hUV' : pauliTau hαβ U.1 = pauliTau hαβ V.1 := congrArg Subtype.val hUV
      rw [pauliTau_mul, pauliTau_inv, hUV', add_neg_cancel]
    exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.disjoint_def.mp hb_free
      (𝒮b.mul_mem U.2 (𝒮b.inv_mem V.2)) ((pauliTau_eq_zero_iff_mem_center hαβ _).mp h0)))
  have hfin_Sbz : Module.finrank (ZMod p) Sb_z = r * (Fintype.card JB - kb) := by
    let _ := Fintype.ofFinite Sb_z
    have hSz : Nat.card Sb_z = p ^ Module.finrank (ZMod p) Sb_z := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V :=
        Sb_z), Nat.card_eq_fintype_card, ZMod.card p]
    refine Nat.pow_right_injective (Fact.out : p.Prime).two_le ?_
    dsimp only; rw [← hSz, ← Nat.card_congr (Equiv.ofBijective _ hbij_Sb), hcard_b', hcard_F,
      ← pow_mul]
  have hSb_iso_z : Sb_z ≤ (traceSympForm p F JB).orthogonal Sb_z := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV,
      rfl⟩; exact (commute_quditPauliGroup_iff hαβ V U).mp (hb_comm V hV U hU)
  obtain ⟨L_b, hLb_le, hLb_nd, hdisj_B, hsup_B⟩ :=
    exists_bilin_decomp (traceSympForm_isAlt p F JB) (traceSympForm_nondegenerate p F JB) hSb_iso_z
  have hmul_sub : r * (Fintype.card JB - kb) + r * kb = r * Fintype.card JB := by
    rw [← mul_add, Nat.sub_add_cancel hkb_le]
  have hdim_Lb : Module.finrank (ZMod p) L_b = 2 * (r * kb) := by
    have hfin_ambB : Module.finrank (ZMod p) (SymplecticSpace F JB) =
      2 * (Fintype.card JB * r) := by
      rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← two_mul]
    have hsum_orthB := LinearMap.BilinForm.finrank_add_finrank_orthogonal
      (traceSympForm_isAlt p F JB).isRefl Sb_z
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot (traceSympForm_nondegenerate p F JB),
      inf_bot_eq, finrank_bot, add_zero, hfin_ambB, hfin_Sbz,
        mul_comm (Fintype.card JB) r] at hsum_orthB
    have hadd_B := Submodule.finrank_sup_add_finrank_inf_eq Sb_z L_b
    rw [hsup_B, disjoint_iff.mp hdisj_B, finrank_bot, add_zero, hfin_Sbz] at hadd_B; omega
  obtain ⟨kb_z, eB, fB, hdim_Lb', heB_mem, hfB_mem, hefB, heeB, hffB, hspan_LB, _⟩ :=
    exists_symplectic_basis_of_nondegenerate_alt (traceSympForm_isAlt p F JB) hLb_nd
  have hkb_z_eq : kb_z = r * kb := by omega
  have hmatch_z : c_z ≤ kb_z := by rw [hc_z_eq, hkb_z_eq]; exact Nat.mul_le_mul_left r hmatch
  have hI_iso : S_I_z ≤ (traceSympForm p F JA).orthogonal S_I_z := fun x hx y hy ↦ by
    have hx' : x ∈ symplecticRadical S := hx
    have hy' : y ∈ symplecticRadical S := hy
    rw [symplecticRadical_def] at hx' hy'
    rw [traceSympForm_apply, traceSymplecticInner_def, mem_symplecticDual_iff.mp hy'.2 x hx'.1,
      map_zero]
  have hI_orth_E : ∀ a ∈ S_I_z, ∀ x ∈ S_E_z, traceSympForm p F JA a x = 0 := fun a ha x hx ↦ by
    have ha' : a ∈ symplecticRadical S := ha
    have hx' : x ∈ S_E := hx
    rw [symplecticRadical_def] at ha'
    have hxS : x ∈ S := by rw [← hsup_A]; exact Submodule.mem_sup_right hx'
    rw [traceSympForm_apply, traceSymplecticInner_def, mem_symplecticDual_iff.mp ha'.2 x hxS,
      map_zero]
  obtain ⟨S_joint, hSjoint_iso, hdim_joint, hdecomp⟩ :=
    combined_subspace_gluing (traceSympForm p F JA) (traceSympForm_isAlt p F JA)
      (traceSympForm p F JB) (traceSympForm_isAlt p F JB)
      (traceSympForm p F (JA ⊕ JB)) (traceSympForm_isAlt p F (JA ⊕ JB))
      (fun a₁ a₂ ↦ by rw [traceSympForm_apply, traceSympForm_apply, traceSymplecticInner_def,
        symplecticInner_padLeft_padLeft]; rfl)
      (fun b₁ b₂ ↦ by rw [traceSympForm_apply, traceSympForm_apply, traceSymplecticInner_def,
        symplecticInner_padRight_padRight]; rfl)
      (fun a b ↦ by rw [traceSympForm_apply, traceSymplecticInner_def,
        symplecticInner_padLeft_padRight, map_zero])
      (fun b a ↦ by rw [traceSympForm_apply, traceSymplecticInner_def,
        symplecticInner_padRight_padLeft, map_zero])
      S_I_z S_E_z hdisj_Az hI_iso hI_orth_E eA fA heA_mem hfA_mem hefA heeA hffA hli_EA_z
      Sb_z L_b hSb_iso_z hLb_le hdisj_B hsup_B eB fB heB_mem hfB_mem hefB heeB hffB
      hspan_LB hmatch_z
  have hdim_joint' : Module.finrank (ZMod p) S_joint = r * (l + Fintype.card JB + c) := by
    have hdim_SI_z : Module.finrank (ZMod p) S_I_z = r * l := by
      have hmul := (Module.finrank_mul_finrank (ZMod p) F (symplecticRadical S)).symm
      change Module.finrank (ZMod p) S_I_z = r * Module.finrank F (symplecticRadical S) at hmul
      rw [hmul, hl]
    rw [hdim_joint, hdim_SI_z, hfin_Sbz, hkb_z_eq, hc_z_eq]
    have hassoc : r * l + r * (Fintype.card JB - kb) + r * kb + r * c =
        r * l + (r * (Fintype.card JB - kb) + r * kb) + r * c := by ring
    rw [hassoc, hmul_sub]; ring
  have htr_iso : ∀ x ∈ S_joint, ∀ y ∈ S_joint, traceSymplecticInner p x y = 0 :=
    fun x hx y hy ↦ (LinearMap.BilinForm.mem_orthogonal_iff.mp (hSjoint_iso hy)) x hx
  obtain ⟨𝒮_joint, hcomm_j, hfree_j, htau_j, hcard_j⟩ :=
    exists_abelian_pauli_lift hαβ S_joint htr_iso
  let _ := Fintype.ofFinite S_joint
  have hcard_Sj : Nat.card S_joint = p ^ Module.finrank (ZMod p) S_joint := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V :=
      S_joint), Nat.card_eq_fintype_card, ZMod.card p]
  have hcard_joint : Nat.card 𝒮_joint = Nat.card F ^ (l + Fintype.card JB + c) := by
    rw [hcard_j, hcard_Sj, hdim_joint', pow_mul, ← hcard_F]
  have hcase :
      ∀ U ∈ pauliCentralizer 𝒮_joint,
        pauliTau hαβ U ∉
          pauliTau hαβ '' (𝒮_joint : Set (Matrix.quditPauliGroup α β (JA ⊕ JB))) →
        eaStabilizerDistance hαβ 𝒮 ≤ pauliWeight hαβ U ∨
          (¬ ((pauliTau hαβ U).1 ∘ Sum.inr = 0 ∧ (pauliTau hαβ U).2 ∘ Sum.inr = 0) ∧
            stabilizerDistance hαβ 𝒮b + 1 ≤ pauliWeight hαβ U) := by
    intro U hU_cent hU_not
    have hU_orth : pauliTau hαβ U ∈ (traceSympForm p F (JA ⊕ JB)).orthogonal S_joint := by
      intro z hz
      have hz' : z ∈ pauliTau hαβ '' (𝒮_joint : Set (Matrix.quditPauliGroup α β (JA ⊕ JB))) := by
        rwa [htau_j]
      obtain ⟨V, hV, rfl⟩ := hz'
      exact (commute_quditPauliGroup_iff hαβ V U).mp ((pauliCentralizer_def 𝒮_joint ▸ hU_cent) V hV)
    have hU_notS : pauliTau hαβ U ∉ S_joint := by rwa [← SetLike.mem_coe, ← htau_j]
    rcases hdecomp (pauliTau hαβ U) hU_orth hU_notS with
        ⟨_, hwA_I, hwA_EA, hwA_notI⟩ | ⟨hwB_not, hwB_orth, hwB_ne, hwA_ne⟩
    · left
      refine eaDist_le_of_dual hαβ 𝒮 S hS htau_AI ?_ hwA_notI
      rw [mem_symplecticDual_iff]; intro y hy
      refine (traceForm_nondegenerate (ZMod p) F).1 (symplecticInner _ y) fun d ↦ ?_
      rw [Algebra.traceForm_apply, mul_comm, ← symplecticInner_smul_right]
      have hdy := S.smul_mem d hy; rw [← hsup_A] at hdy
      obtain ⟨yI, hyI, yE, hyE, hyEq⟩ := Submodule.mem_sup.mp hdy
      have h1 := hwA_I yI hyI
      rw [traceSympForm_apply, traceSymplecticInner_def] at h1
      obtain ⟨a, b, rfl⟩ := hspan_EA_z yE hyE
      have h2 : traceSympForm p F JA
          ((pauliTau hαβ U).1 ∘ Sum.inl, (pauliTau hαβ U).2 ∘ Sum.inl)
          (∑ i : Fin c_z, (a i • eA i + b i • fA i)) = 0 := by
        simp only [map_sum, map_add, map_smul, smul_eq_mul]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [(hwA_EA i).1, (hwA_EA i).2, mul_zero, mul_zero, add_zero]
      rw [traceSympForm_apply, traceSymplecticInner_def] at h2
      rw [← hyEq, symplecticInner_add_right, map_add, h1, h2, add_zero]
    · right
      refine bobDist_succ_le_of_orth hαβ 𝒮b (fun V hV ↦ ?_) hwB_not hwB_ne hwA_ne
      exact (traceSympForm_isAlt p F JB).isRefl _ _
        ((LinearMap.BilinForm.mem_orthogonal_iff.mp hwB_orth) (pauliTau hαβ V) ⟨V, hV, rfl⟩)
  have hbound : ∀ U ∈ pauliCentralizer 𝒮_joint,
      pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮_joint : Set (Matrix.quditPauliGroup α β (JA ⊕ JB))) →
      min (eaStabilizerDistance hαβ 𝒮) (stabilizerDistance hαβ 𝒮b + 1) ≤ pauliWeight hαβ U :=
    fun U hU_cent hU_not ↦ (hcase U hU_cent hU_not).elim (le_trans (min_le_left _ _))
      fun h ↦ le_trans (min_le_right _ _) h.2
  let Q : EAQECCNe hαβ JA JB :=
    { aliceStabilizer := 𝒮
      bobStabilizer := 𝒮b
      jointStabilizer := 𝒮_joint
      aliceSubspace := S
      aliceIsotropicDim := l
      numEbits := c
      bobLogicalDim := kb
      alice_tau := hS
      alice_isotropic_finrank := hl
      alice_finrank := hdimS
      bob_abelian := hb_comm
      bob_scalarFree := hb_free
      bob_card := hcard_b
      matching := hmatch
      joint_abelian := hcomm_j
      joint_scalarFree := hfree_j
      joint_card := hcard_joint
      joint_distance_bound := hbound
      pure_alice_distance_bound := fun U hU_cent hU_not h1 h2 ↦
        (hcase U hU_cent hU_not).elim id fun h ↦ absurd ⟨h1, h2⟩ h.1 }
  exact ⟨Q, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Q.finrank_joint_stabilizerCodeSpace,
    fun hlt ↦ Q.min_le_joint_stabilizerDistance hlt⟩

/-- **`F`-Subspace `EAQECCNe` Combination Theorem**: given Alice's EA-stabilizer `𝒮`
(`dim S_I = l`, `dim S_E = 2c`) and Bob's Abelian scalar-free stabilizer `𝒮^b` projecting onto an
`F`-subspace `S^b` (`dim S^b = m - k_b`) with `k_b ≥ c`, there exists a combination `EAQECCNe`
structure `𝒬_c^{ea} = [[n, k, d_{ea}; c]]_q + [[m, k_b, d_b]]_q` with `k = n - c - l`. -/
theorem theorem_3_subspace_eaqeccNe {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β JA))
    (S : Submodule F (SymplecticSpace F JA))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β JA)) =
      (S : Set (SymplecticSpace F JA)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c)
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB))
    (Sb : Submodule F (SymplecticSpace F JB))
    (hSb : pauliTau hαβ '' (𝒮b : Set (Matrix.quditPauliGroup α β JB)) =
      (Sb : Set (SymplecticSpace F JB)))
    (hb_comm : ∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V)
    (hb_free : Disjoint 𝒮b (Subgroup.center (Matrix.quditPauliGroup α β JB)))
    {kb : ℕ} (hdimSb : Module.finrank F Sb + kb = Fintype.card JB)
    (hmatch : c ≤ kb) :
    ∃ Q : EAQECCNe hαβ JA JB,
      Q.aliceStabilizer = 𝒮 ∧
      Q.bobStabilizer = 𝒮b ∧
      Q.aliceSubspace = S ∧
      Q.aliceIsotropicDim = l ∧
      Q.numEbits = c ∧
      Q.bobLogicalDim = kb ∧
      Q.codeDim = Fintype.card JA - c - l := by
  have hcard_b : Nat.card 𝒮b * Nat.card F ^ kb = Nat.card F ^ Fintype.card JB := by
    rw [card_pauliSubgroup_of_pauliTau_eq hαβ 𝒮b hb_free Sb hSb rfl, ← pow_add, hdimSb]
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7, _, _⟩ :=
    theorem_3_combination_eaqeccNe hαβ 𝒮 S hS hl hdimS 𝒮b hb_comm hb_free hcard_b hmatch
  exact ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩

/-- **Remark 1(1)** (`arXiv:2605.23119v1`, Section 3.2, line 415): when an EAQECC
`[[n, k, d_{ea}; c]]_q` is equivalent to an `[[n + c, k, d]]_q` QECC, choosing Bob's trivial
stabilizer `𝒮^b = ⊥` (`{I}`) on `c` ebits yields a properly matching combination
`𝒬_c^{ea} = [[n, k, d_{ea}; c]]_q + [[c, c, 1]]_q`. -/
theorem remark_1_case_1 {JA : Type*} [Fintype JA] [DecidableEq JA]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β JA))
    (S : Submodule F (SymplecticSpace F JA))
    (hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β JA)) =
      (S : Set (SymplecticSpace F JA)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c) :
    IsProperlyMatchingSubgroup hαβ 𝒮 (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))) ∧
    (1 ≤ c → stabilizerDistance hαβ (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))) = 1) ∧
    ∃ Q : EAQECCNe hαβ JA (Fin c),
      Q.aliceStabilizer = 𝒮 ∧
      Q.bobStabilizer = ⊥ ∧
      Q.bobLogicalDim = c ∧
      Q.codeDim = Fintype.card JA - c - l := by
  have hbot_tau : pauliTau hαβ '' ((⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))) :
      Set (Matrix.quditPauliGroup α β (Fin c))) =
      ((⊥ : Submodule F (SymplecticSpace F (Fin c))) : Set (SymplecticSpace F (Fin c))) := by
    ext x; simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_bot, exists_eq_left,
      pauliTau_one, Submodule.mem_bot]; exact eq_comm
  have hbot_comm : ∀ U ∈ (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))),
      ∀ V ∈ (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))), Commute U V := by
    intro U hU V hV; rw [Subgroup.mem_bot.mp hU, Subgroup.mem_bot.mp hV]
  have hbot_free : Disjoint (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c)))
      (Subgroup.center (Matrix.quditPauliGroup α β (Fin c))) := disjoint_bot_left
  have hbot_dim : Module.finrank F (⊥ : Submodule F (SymplecticSpace F (Fin c))) + c =
      Fintype.card (Fin c) := by simp
  have hprop : IsProperlyMatchingSubgroup hαβ 𝒮
      (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))) :=
    isProperlyMatchingSubgroup_of_subspace hαβ S hS hl hdimS ⊥ ⊥ hbot_tau hbot_comm
      hbot_free hbot_dim
  have hdist1 : 1 ≤ c →
      stabilizerDistance hαβ (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))) = 1 := by
    intro hc
    have hlt : Module.finrank F (⊥ : Submodule F (SymplecticSpace F (Fin c))) <
        Fintype.card (Fin c) := by simp; omega
    have hge := one_le_stabilizerDistance_of_finrank_lt hαβ
      (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))) ⊥ hbot_tau hlt
    let i0 : Fin c := ⟨0, hc⟩
    let U0 : Matrix.quditPauliGroup α β (Fin c) :=
      pauliLiftGroupElem (α := α) (β := β) (Pi.single i0 1, 0)
    have hU0_tau : pauliTau hαβ U0 = (Pi.single i0 1, 0) := pauliTau_pauliLiftGroupElem hαβ _
    have hU0_cent : U0 ∈ pauliCentralizer (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))) := by
      rw [pauliCentralizer_bot]; exact Subgroup.mem_top U0
    have hU0_not : pauliTau hαβ U0 ∉
        pauliTau hαβ '' ((⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))) :
          Set (Matrix.quditPauliGroup α β (Fin c))) := by
      rw [hbot_tau, hU0_tau]; simp only [SetLike.mem_coe, Submodule.mem_bot]
      intro h0; have := congrFun (congrArg Prod.fst h0) i0; simp at this
    have hwt1 : pauliWeight hαβ U0 = 1 := by
      classical
      rw [pauliWeight_def, hU0_tau, symplecticWeight_def]
      have hfilt : (Finset.univ.filter fun j : Fin c ↦
          (Pi.single i0 (1 : F) : Fin c → F) j ≠ 0 ∨ (0 : Fin c → F) j ≠ 0) = {i0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq,
          not_true_eq_false, or_false, Finset.mem_singleton]
        by_cases hji : j = i0 <;> simp [hji]
      rw [hfilt, Finset.card_singleton]
    have hle := stabilizerDistance_le_of_mem hαβ
      (⊥ : Subgroup (Matrix.quditPauliGroup α β (Fin c))) hU0_cent hU0_not
    omega
  obtain ⟨Q, hQ1, hQ2, _, _, _, hQ6, hQ7⟩ :=
    theorem_3_subspace_eaqeccNe hαβ 𝒮 S hS hl hdimS ⊥ ⊥ hbot_tau hbot_comm hbot_free
      hbot_dim le_rfl
  exact ⟨hprop, hdist1, Q, hQ1, hQ2, hQ6, hQ7⟩

/-- **Remark 1(2)** (`arXiv:2605.23119v1`, Section 3.2, line 418): choosing any properly matching
stabilizer `𝒮^b` (`k_b = c`) yields `𝒬_c^{ea} = [[n, k, d_{ea}; c]]_q + [[m, c, d_b]]_q`. -/
theorem remark_1_case_2 {JA JB : Type*} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β JA))
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB))
    (hprop : IsProperlyMatchingSubgroup hαβ 𝒮 𝒮b) :
    ∃ Q : EAQECCNe hαβ JA JB,
      Q.aliceStabilizer = 𝒮 ∧
      Q.bobStabilizer = 𝒮b ∧
      Q.bobLogicalDim = Q.numEbits := by
  obtain ⟨S, l, c, hS, hl, hdimS, hb_comm, hb_free, hcard_b⟩ := hprop
  obtain ⟨Q, hQ1, hQ2, _, _, hQ5, hQ6, _, _, _⟩ :=
    theorem_3_combination_eaqeccNe hαβ 𝒮 S hS hl hdimS 𝒮b hb_comm hb_free hcard_b le_rfl
  exact ⟨Q, hQ1, hQ2, hQ6.trans hQ5.symm⟩

/-- **Symplectic Formulation** (`arXiv:2605.23119v1`, Theorem 4): given `S ≤ SymplecticSpace F JA`
with `dim S_I = l`, `dim S = l + 2c`, and an isotropic subspace `S^b ≤ SymplecticSpace F JB` of
dimension `r` with `c ≤ m - r`, there exists a combination EAQECC-Ne with `k = n - c - l` and
`k_b = m - r`. -/
theorem theorem_4_symplectic_eaqeccNe {JA JB : Type*} [Fintype JA] [DecidableEq JA]
    [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (S : Submodule F (SymplecticSpace F JA))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c)
    (Sb : Submodule F (SymplecticSpace F JB))
    (hb_iso : IsSymplecticIsotropic Sb)
    {r : ℕ} (hr : Module.finrank F Sb = r)
    (hmatch : c ≤ Fintype.card JB - r) :
    ∃ Q : EAQECCNe hαβ JA JB,
      Q.aliceSubspace = S ∧
      pauliTau hαβ '' (Q.bobStabilizer : Set (Matrix.quditPauliGroup α β JB)) =
        (Sb : Set (SymplecticSpace F JB)) ∧
      Q.aliceIsotropicDim = l ∧
      Q.numEbits = c ∧
      Q.bobLogicalDim = Fintype.card JB - r ∧
      Q.codeDim = Fintype.card JA - c - l := by
  let 𝒮 : Subgroup (Matrix.quditPauliGroup α β JA) :=
    pauliTauComap hαβ (S.restrictScalars (ZMod p))
  have hS : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β JA)) =
      (S : Set (SymplecticSpace F JA)) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, 𝒮, mem_pauliTauComap_iff,
      Submodule.restrictScalars_mem]
    exact ⟨fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx,
      fun hx ↦ ⟨pauliLiftGroupElem x, by rwa [pauliTau_pauliLiftGroupElem],
        pauliTau_pauliLiftGroupElem hαβ x⟩⟩
  have htr_Sb : ∀ x ∈ Sb.restrictScalars (ZMod p),
      ∀ y ∈ Sb.restrictScalars (ZMod p), traceSymplecticInner p x y = 0 := by
    intro x hx y hy
    rw [traceSymplecticInner_def, isSymplecticIsotropic_iff.mp hb_iso x hx y hy, map_zero]
  obtain ⟨𝒮b, hb_comm, hb_free, hSb, _⟩ :=
    exists_abelian_pauli_lift hαβ (Sb.restrictScalars (ZMod p)) htr_Sb
  have hSb' : pauliTau hαβ '' (𝒮b : Set (Matrix.quditPauliGroup α β JB)) =
      (Sb : Set (SymplecticSpace F JB)) := hSb
  have hdimSb : Module.finrank F Sb + (Fintype.card JB - r) = Fintype.card JB := by
    have hle : r ≤ Fintype.card JB := by
      have hsum := finrank_add_finrank_symplecticDual Sb
      have hle_dual : Module.finrank F Sb ≤ Module.finrank F (symplecticDual Sb) :=
        Submodule.finrank_mono hb_iso
      omega
    omega
  obtain ⟨Q, _, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩ :=
    theorem_3_subspace_eaqeccNe hαβ 𝒮 S hS hl hdimS 𝒮b Sb hSb' hb_comm hb_free hdimSb hmatch
  exact ⟨Q, hQ3, hQ2 ▸ hSb', hQ4, hQ5, hQ6, hQ7⟩

/-- **Additive Code Formulation** (`arXiv:2605.23119v1`, Theorem 5): given an `F`-linear additive
code `C ≤ JA → K` (`[K : F] = 2`, `β^2 - β̄^2 ≠ 0`) with `dim_F R_a(C) = l`, `dim_F C = l + 2c`,
and a trace-alternating self-orthogonal additive code `C^b ≤ JB → K` of `F`-dimension `r` with
`c ≤ m - r`, there exists a combination EAQECC-Ne with `k = n - c - l` and `k_b = m - r`. -/
theorem theorem_5_additive_eaqeccNe {K JA JB : Type*} [Field K] [Finite K] [Algebra F K]
    [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hdeg : Module.finrank F K = 2) {βK : K}
    (hβK : βK ^ 2 - (quadConj F K βK) ^ 2 ≠ 0)
    (C : Submodule F (JA → K))
    {l c : ℕ} (hl : Module.finrank F (additiveAltRadical F K βK C) = l)
    (hdimC : Module.finrank F C = l + 2 * c)
    (Cb : Submodule F (JB → K))
    (hb_so : IsAltSelfOrthogonal F K βK Cb)
    {r : ℕ} (hr : Module.finrank F Cb = r)
    (hmatch : c ≤ Fintype.card JB - r) :
    ∃ Q : EAQECCNe hαβ JA JB,
      Q.aliceIsotropicDim = l ∧
      Q.numEbits = c ∧
      Q.bobLogicalDim = Fintype.card JB - r ∧
      Q.codeDim = Fintype.card JA - c - l := by
  let eA := phiLinearEquiv F K hdeg hβK JA
  let eB := phiLinearEquiv F K hdeg hβK JB
  let S : Submodule F (SymplecticSpace F JA) := C.comap eA.toLinearMap
  let Sb : Submodule F (SymplecticSpace F JB) := Cb.comap eB.toLinearMap
  have hS_map : S.map eA.toLinearMap = C := Submodule.map_comap_eq_of_surjective eA.surjective C
  have hSb_map : Sb.map eB.toLinearMap = Cb := Submodule.map_comap_eq_of_surjective eB.surjective Cb
  have hrad_eq : (symplecticRadical S).map eA.toLinearMap = additiveAltRadical F K βK C := by
    rw [symplecticRadical_def, Submodule.map_inf _ eA.injective,
      map_symplecticDual_phiLinearEquiv F K hdeg hβK S, hS_map, additiveAltRadical_def]
  have hl_S : Module.finrank F (symplecticRadical S) = l := by
    rw [← LinearEquiv.finrank_map_eq eA (symplecticRadical S), hrad_eq, hl]
  have hdim_S : Module.finrank F S = l + 2 * c := by
    rw [← LinearEquiv.finrank_map_eq eA S, hS_map, hdimC]
  have hb_iso : IsSymplecticIsotropic Sb := by
    rw [isSymplecticIsotropic_iff]
    intro x hx y hy
    have hxy := (isAltSelfOrthogonal_iff F K βK Cb).mp hb_so (eB y) hy (eB x) hx
    change traceAlternatingInner F K βK (phiMap F K βK y) (phiMap F K βK x) = 0 at hxy
    rwa [traceAlternatingInner_phiMap F K hdeg hβK, symplecticInner_neg_swap, neg_eq_zero] at hxy
  have hr_Sb : Module.finrank F Sb = r := by
    rw [← LinearEquiv.finrank_map_eq eB Sb, hSb_map, hr]
  obtain ⟨Q, _, _, hQ3, hQ4, hQ5, hQ6⟩ :=
    theorem_4_symplectic_eaqeccNe hαβ S hl_S hdim_S Sb hb_iso hr_Sb hmatch
  exact ⟨Q, hQ3, hQ4, hQ5, hQ6⟩

/-- Characteristic-`2` specialization of Theorem 5 using the standard trace inner product
`traceInner F K` directly when `Algebra.trace F K βK = 1`. -/
theorem theorem_5_additive_eaqeccNe_charTwo {K JA JB : Type*} [Field K] [Finite K] [Algebra F K]
    [CharP K 2] [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hdeg : Module.finrank F K = 2) {βK : K}
    (htr : Algebra.trace F K βK = 1)
    (C : Submodule F (JA → K))
    {l c : ℕ} (hl : Module.finrank F (additiveAltRadical F K βK C) = l)
    (hdimC : Module.finrank F C = l + 2 * c)
    (Cb : Submodule F (JB → K))
    (hb_so : ∀ u ∈ Cb, ∀ v ∈ Cb, traceInner F K u v = 0)
    {r : ℕ} (hr : Module.finrank F Cb = r)
    (hmatch : c ≤ Fintype.card JB - r) :
    ∃ Q : EAQECCNe hαβ JA JB,
      Q.aliceIsotropicDim = l ∧
      Q.numEbits = c ∧
      Q.bobLogicalDim = Fintype.card JB - r ∧
      Q.codeDim = Fintype.card JA - c - l := by
  have h1 : βK + quadConj F K βK = 1 := by
    rw [← algebraMap_trace_eq_add_quadConj F K hdeg, htr, map_one]
  have hβK : βK ^ 2 - (quadConj F K βK) ^ 2 ≠ 0 := by
    rw [sub_eq_add_neg, CharTwo.neg_eq]
    have hsq : βK ^ 2 + (quadConj F K βK) ^ 2 = 1 := by
      linear_combination (βK + quadConj F K βK + 1) * h1 -
        (βK * quadConj F K βK) * (CharTwo.two_eq_zero : (2 : K) = 0)
    rw [hsq]
    exact one_ne_zero
  have hb_alt : IsAltSelfOrthogonal F K βK Cb := by
    rw [isAltSelfOrthogonal_iff]
    intro u hu v hv
    rw [traceAlternatingInner_eq_traceInner_of_charTwo F K hdeg htr]
    exact hb_so u hu v hv
  exact theorem_5_additive_eaqeccNe hαβ hdeg hβK C hl hdimC Cb hb_alt hr hmatch

end CombinationFormalism

private lemma exists_quad_elem_sq_sub_quadConj_sq_ne_zero
    {F K : Type*} [Field F] [Finite F] [Field K] [Finite K] [Algebra F K]
    (hdeg : Module.finrank F K = 2) :
    ∃ βK : K, βK ^ 2 - (quadConj F K βK) ^ 2 ≠ 0 := by
  let R : Submodule F K := LinearMap.range (Algebra.linearMap F K)
  have hR_fin : Module.finrank F R = 1 := by
    rw [LinearMap.finrank_range_of_inj (algebraMap F K).injective, Module.finrank_self]
  have hR_ne : R ≠ ⊤ := fun htop ↦ by
    have h2 : Module.finrank F R = 2 := by rw [htop, finrank_top, hdeg]
    omega
  obtain ⟨γ, hγ_not⟩ : ∃ γ : K, γ ∉ R := by
    by_contra! h
    exact hR_ne (eq_top_iff.mpr fun x _ ↦ h x)
  have hγ_range : γ ∉ (algebraMap F K).range := fun ⟨c, hc⟩ ↦ hγ_not ⟨c, hc⟩
  have hdiff_ne : γ - quadConj F K γ ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (mt (quadConj_eq_self_iff F K γ).mp hγ_range))
  have hsum_eq : γ + quadConj F K γ = algebraMap F K (Algebra.trace F K γ) :=
    (algebraMap_trace_eq_add_quadConj F K hdeg γ).symm
  by_cases htr : Algebra.trace F K γ = 0
  · rw [htr, map_zero] at hsum_eq
    have htwo_ne : (2 : K) ≠ 0 := fun h2 ↦ hdiff_ne (by
      calc γ - quadConj F K γ
          = (γ + quadConj F K γ) - 2 * quadConj F K γ := by ring
        _ = 0 := by rw [hsum_eq, h2, zero_mul, sub_zero])
    refine ⟨1 + γ, ?_⟩
    have hconj1 : quadConj F K (1 + γ) = 1 + quadConj F K γ := by rw [map_add, map_one]
    have hfac : (1 + γ) ^ 2 - (quadConj F K (1 + γ)) ^ 2 =
        (γ - quadConj F K γ) * (2 + (γ + quadConj F K γ)) := by
      rw [hconj1]; ring
    rw [hfac, hsum_eq, add_zero]
    exact mul_ne_zero hdiff_ne htwo_ne
  · refine ⟨γ, ?_⟩
    have hfac : γ ^ 2 - (quadConj F K γ) ^ 2 =
        (γ - quadConj F K γ) * algebraMap F K (Algebra.trace F K γ) := by
      rw [← hsum_eq]; ring
    rw [hfac]
    exact mul_ne_zero hdiff_ne (mt ((map_eq_zero_iff _ (algebraMap F K).injective).mp) htr)

/-- **Linear Code Formulation** (`arXiv:2605.23119v1`, Corollary 1): given a `K`-linear code
`D ≤ JA → K` (`[K : F] = 2`) of `K`-dimension `u` with Hermitian radical dimension `r`, and a
Hermitian self-orthogonal `K`-linear code `D^b ≤ JB → K` of `K`-dimension `v` with
`c = u - r ≤ k_b = m - 2v`, there exists a combination EAQECC-Ne with `k = n - c - 2r`. -/
theorem corollary_1_linear_eaqeccNe {p : ℕ} [Fact p.Prime] {F I K JA JB : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} [Field K] [Finite K] [Algebra F K]
    [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hdeg : Module.finrank F K = 2)
    (D : Submodule K (JA → K))
    {u r : ℕ} (hu : Module.finrank K D = u)
    (hr : Module.finrank K (hermitianRadical F K D) = r)
    (Db : Submodule K (JB → K))
    (hb_so : Db ≤ hermitianDual F K Db)
    {v : ℕ} (hv : Module.finrank K Db = v)
    (hmatch : u - r ≤ Fintype.card JB - 2 * v) :
    ∃ Q : EAQECCNe hαβ JA JB,
      Q.aliceIsotropicDim = 2 * r ∧
      Q.numEbits = u - r ∧
      Q.bobLogicalDim = Fintype.card JB - 2 * v ∧
      Q.codeDim = Fintype.card JA - (u - r) - 2 * r := by
  obtain ⟨βK, hβK⟩ := exists_quad_elem_sq_sub_quadConj_sq_ne_zero (F := F) (K := K) hdeg
  have hrad_eq : additiveAltRadical F K βK (D.restrictScalars F) =
      (hermitianRadical F K D).restrictScalars F := by
    rw [additiveAltRadical_def, ← hermitianDual_eq_additiveAltDual F K hβK D, hermitianRadical_def]
    rfl
  have hl_res : Module.finrank F (additiveAltRadical F K βK (D.restrictScalars F)) = 2 * r := by
    rw [hrad_eq]
    have hmul := (Module.finrank_mul_finrank F K (hermitianRadical F K D)).symm
    change Module.finrank F ((hermitianRadical F K D).restrictScalars F) = _ at hmul
    rw [hmul, hdeg, hr]
  have hr_le_u : r ≤ u := by
    rw [← hr, ← hu, hermitianRadical_def]
    exact Submodule.finrank_mono inf_le_left
  have hdim_res : Module.finrank F (D.restrictScalars F) = 2 * r + 2 * (u - r) := by
    have hmul := (Module.finrank_mul_finrank F K D).symm
    change Module.finrank F (D.restrictScalars F) = _ at hmul
    rw [hmul, hdeg, hu]
    omega
  have hb_alt : IsAltSelfOrthogonal F K βK (Db.restrictScalars F) := by
    rw [isAltSelfOrthogonal_def, ← hermitianDual_eq_additiveAltDual F K hβK Db]
    exact hb_so
  have hdim_Db : Module.finrank F (Db.restrictScalars F) = 2 * v := by
    have hmul := (Module.finrank_mul_finrank F K Db).symm
    change Module.finrank F (Db.restrictScalars F) = _ at hmul
    rw [hmul, hdeg, hv]
  exact theorem_5_additive_eaqeccNe hαβ hdeg hβK (D.restrictScalars F) hl_res hdim_res
    (Db.restrictScalars F) hb_alt hdim_Db hmatch

end Papers.arxiv_2605_23119
