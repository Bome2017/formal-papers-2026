module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, "Certifying unknown-basis
   pure-state entanglement dimensionality with few measurement settings", arXiv:2601.11040,
   https://arxiv.org/abs/2601.11040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11040.MainTheorems
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Computational Basis Scenario (Appendix E, `main.tex:614-699`)

This module formalizes Appendix E of `arXiv:2601.11040`, analyzing the worst-case scenario
where the Schmidt basis vectors `{|l_i⟩}` belong to the $n$-qubit computational basis
`{|a⟩ : a ∈ A}` (`A ⊆ (Fin n → ZMod 2)`, `|A| = χ`):

## Main definitions
- `shiftedSet`, `sumset`: the shifted set $\overline{\mathcal{A} + x}$ and sumset
  $\overline{\mathcal{A} + \mathcal{A}}$ (`main.tex:626`).
- `compFrameVec`, `compDiagUnitVec`, `projCompFrameVec`: the unnormalized computational-basis
  frame vectors $|v_{x,z}\rangle$ (`main.tex:622,634`) and their projections
  $|\widetilde{v}_{x,z}\rangle$.

## Main results
- `inner_compFrameVec_eq_zero_of_ne`, `finrank_span_compFrameVec_eq_sum`,
  `finrank_span_projCompFrameVec_eq_sum`: block orthogonality and rank additivity across
  distinct Pauli $X$-strings `x` (`main.tex:637-651`).
- `sum_neg_one_pow_bitDot_mul`: character orthogonality on $\mathbb{F}_2^n$ (`main.tex:665`).
- `computational_basis_block_full_rank`, `computational_basis_block_full_rank_of_two_le`:
  **Appendix E Lemma** (`main.tex:673-678`), showing $N = O(\chi \log(\chi / \eta))$ uniform
  $Z$-strings suffice to attain full rank $|\mathcal{A} \cap (\mathcal{A} + x)|$ in each
  $x$-block.
- `computational_basis_zero_block_full_rank`: projected $x = 0$ block achieving rank
  $\chi - 1$ (`main.tex:692`).
- `muZero_computational_basis_eq`: exact worst-case sharpness $\mu_0 = d\chi$ (`main.tex:301`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2601_11040

/-! ### Section 1: Shifted sets, sumsets, and computational-basis frame vectors -/

/-- Shifted subset `\overline{A + x} = {a + x : a ∈ A}` in `𝔽₂ⁿ` (`main.tex:626`). -/
@[expose] def shiftedSet {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
  A.image (· + x)

/-- Sumset `\overline{A + A} = {a + b : a, b ∈ A}` in `𝔽₂ⁿ` (`main.tex:626`). -/
@[expose] def sumset {n : ℕ} (A : Finset (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  A.biUnion fun a ↦ A.image (a + ·)

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Involution property of addition in `𝔽₂ⁿ`: `a + x + x = a`. -/
theorem zmod2_vec_add_cancel {n : ℕ} (a x : Fin n → ZMod 2) : a + x + x = a := by
  ext i
  simp only [Pi.add_apply]
  have h : x i + x i = 0 := by
    rcases zmod2_cases (x i) with hx | hx <;> rw [hx] <;> decide
  rw [add_assoc, h, add_zero]

/-- Membership in `shiftedSet A x`: `b ∈ A + x ↔ b + x ∈ A`. -/
theorem mem_shiftedSet_iff {n : ℕ} {A : Finset (Fin n → ZMod 2)} {x b : Fin n → ZMod 2} :
    b ∈ shiftedSet A x ↔ b + x ∈ A := by
  simp only [shiftedSet, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [zmod2_vec_add_cancel]
  · intro h
    exact ⟨b + x, h, zmod2_vec_add_cancel b x⟩

/-- Membership in `sumset A`: `x ∈ A + A ↔ (A ∩ shiftedSet A x).Nonempty`. -/
theorem mem_sumset_iff_inter_nonempty {n : ℕ} {A : Finset (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} :
    x ∈ sumset A ↔ (A ∩ shiftedSet A x).Nonempty := by
  simp only [sumset, Finset.mem_biUnion, Finset.mem_image, Finset.Nonempty, Finset.mem_inter,
    mem_shiftedSet_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, ha, ?_⟩
    have heq : a + (a + b) = b := by
      rw [add_comm a b, add_comm a (b + a), zmod2_vec_add_cancel]
    rwa [heq]
  · rintro ⟨a, ha, hax⟩
    refine ⟨a, ha, a + x, hax, ?_⟩
    rw [add_comm a x, add_comm a (x + a), zmod2_vec_add_cancel]

/-- Unnormalized computational-basis frame vector
`|v_{x,z}⟩ = ∑_{a,b ∈ A} ⟨a | W_{x,z} | b⟩ |e_{a,b}⟩` (`main.tex:622, 634`). -/
@[expose] def compFrameVec {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (x z : Fin n → ZMod 2) : EuclideanSpace ℂ (A × A) :=
  WithLp.toLp 2 fun p ↦ pauliWeyl n x z p.1.1 p.2.1

/-- Explicit entry formula for `compFrameVec` (`main.tex:634-635`, with exact sign `(-1)^{z·b}`). -/
theorem compFrameVec_apply {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (x z : Fin n → ZMod 2) (p : A × A) :
    (compFrameVec A x z).ofLp p =
      if p.1.1 = x + p.2.1 then
        Complex.I ^ bitDot x z * (-1 : ℂ) ^ bitDot z p.2.1
      else 0 := by
  simpa [compFrameVec] using pauliWeyl_entry n x z p.1.1 p.2.1

/-- Normalized diagonal vector `|e_I⟩ = |A|^(-1/2) ∑_{a ∈ A} |e_{a,a}⟩` (`main.tex:645`). -/
@[expose] def compDiagUnitVec {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    EuclideanSpace ℂ (A × A) :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt A.card : ℝ) : ℂ)⁻¹ else 0

/-- Projected computational-basis frame vector
`|ṽ_{x,z}⟩ = (I - |e_I⟩⟨e_I|) |v_{x,z}⟩` (`main.tex:622`). -/
@[expose] def projCompFrameVec {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (x z : Fin n → ZMod 2) : EuclideanSpace ℂ (A × A) :=
  compFrameVec A x z - ⟪compDiagUnitVec A, compFrameVec A x z⟫_ℂ • compDiagUnitVec A

/-- Norm of `compDiagUnitVec A` is `1` whenever `A` is nonempty. -/
theorem norm_compDiagUnitVec {n : ℕ} {A : Finset (Fin n → ZMod 2)} (hA : A.Nonempty) :
    ‖compDiagUnitVec A‖ = 1 := by
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hsq : ‖compDiagUnitVec A‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner (a : A) :
        ∑ b : A, ‖(compDiagUnitVec A).ofLp (a, b)‖ ^ 2 = (A.card : ℝ)⁻¹ := by
      have hterm (b : A) :
          ‖(compDiagUnitVec A).ofLp (a, b)‖ ^ 2 = if a = b then (A.card : ℝ)⁻¹ else 0 := by
        by_cases hab : a = b
        · simp [compDiagUnitVec, hab, Real.sq_sqrt hpos.le]
        · simp [compDiagUnitVec, hab]
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (compDiagUnitVec A)]

/-- Exact squared norm `‖|v_{x,z}⟩‖² = |A ∩ (A + x)|` (`main.tex:687`). -/
theorem norm_sq_compFrameVec {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (x z : Fin n → ZMod 2) :
    ‖compFrameVec A x z‖ ^ 2 = ((A ∩ shiftedSet A x).card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hinner (a : A) :
      ∑ b : A, ‖(compFrameVec A x z).ofLp (a, b)‖ ^ 2 =
        if a.1 ∈ shiftedSet A x then (1 : ℝ) else 0 := by
    have hterm (b : A) :
        ‖(compFrameVec A x z).ofLp (a, b)‖ ^ 2 = if b.1 = a.1 + x then 1 else 0 := by
      rw [compFrameVec_apply]
      have hiff : a.1 = x + b.1 ↔ b.1 = a.1 + x := by
        constructor
        · intro h; rw [h, add_comm x b.1, zmod2_vec_add_cancel]
        · intro h; rw [h, ← add_assoc, add_comm x a.1, zmod2_vec_add_cancel]
      by_cases h1 : a.1 = x + b.1
      · have h2 : b.1 = a.1 + x := hiff.mp h1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        simp [norm_pow]
      · have h2 : b.1 ≠ a.1 + x := fun hb ↦ h1 (hiff.mpr hb)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        simp
    simp_rw [hterm]
    by_cases hmem : a.1 ∈ shiftedSet A x
    · simp only [hmem, ↓reduceIte]
      have hax : a.1 + x ∈ A := mem_shiftedSet_iff.mp hmem
      rw [Finset.sum_eq_single ⟨a.1 + x, hax⟩]
      · simp
      · intro b _ hb
        exact ite_eq_right_iff.mpr fun hval ↦ absurd (Subtype.ext hval) hb
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      exact ite_eq_right_iff.mpr fun hval ↦ absurd (mem_shiftedSet_iff.mpr (hval ▸ b.2)) hmem
  simp_rw [hinner]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun a _ ↦ a.1)
    (fun a ha ↦ Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩)
    (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_inter.mp ha).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp ha).2⟩, rfl⟩)

/-- For `x ≠ 0`, `|v_{x,z}⟩` is orthogonal to `|e_I⟩`, so `|ṽ_{x,z}⟩ = |v_{x,z}⟩`. -/
theorem projCompFrameVec_eq_of_ne_zero {n : ℕ} (A : Finset (Fin n → ZMod 2))
    {x : Fin n → ZMod 2} (hx : x ≠ 0) (z : Fin n → ZMod 2) :
    projCompFrameVec A x z = compFrameVec A x z := by
  have hinner : ⟪compDiagUnitVec A, compFrameVec A x z⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
    by_cases hab : a = b
    · subst hab
      have hne : a.1 ≠ x + a.1 := by
        intro heq
        have hx0 : x = 0 := by
          ext i
          have hi := congr_fun heq i
          simp only [Pi.add_apply] at hi
          have := add_right_cancel (b := a.1 i) (by simpa [zero_add] using hi.symm)
          exact this
        exact hx hx0
      simp [compFrameVec_apply, hne]
    · simp [compDiagUnitVec, hab]
  simp [projCompFrameVec, hinner]

/-! ### Section 2: Block orthogonality and rank additivity (`main.tex:637-651`) -/

/-- Vectors from distinct `X`-blocks are orthogonal (`main.tex:637`):
`x ≠ x' ⟹ ⟨v_{x,z} | v_{x',z'}⟩ = 0`. -/
theorem inner_compFrameVec_eq_zero_of_ne {n : ℕ} (A : Finset (Fin n → ZMod 2))
    {x x' : Fin n → ZMod 2} (hxx' : x ≠ x') (z z' : Fin n → ZMod 2) :
    ⟪compFrameVec A x z, compFrameVec A x' z'⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
  simp only [Pi.star_apply]
  rw [compFrameVec_apply, compFrameVec_apply]
  by_cases h1 : a.1 = x + b.1
  · simp [h1, hxx']
  · simp [h1]

/-- For `x ≠ x'`, even the projected vectors `|ṽ_{x,z}⟩` and `|ṽ_{x',z'}⟩` are orthogonal. -/
theorem inner_projCompFrameVec_eq_zero_of_ne {n : ℕ} (A : Finset (Fin n → ZMod 2))
    {x x' : Fin n → ZMod 2} (hxx' : x ≠ x') (z z' : Fin n → ZMod 2) :
    ⟪projCompFrameVec A x z, projCompFrameVec A x' z'⟫_ℂ = 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [projCompFrameVec_eq_of_ne_zero A hxx'.symm z']
    have hdiag : ⟪compDiagUnitVec A, compFrameVec A x' z'⟫_ℂ = 0 := by
      have h := projCompFrameVec_eq_of_ne_zero A hxx'.symm z'
      -- Direct check on diagonal entries since `x' ≠ 0`.
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
      by_cases hab : a = b
      · subst hab
        have hne : a.1 ≠ x' + a.1 := fun heq ↦ hxx'.symm (by
          ext i; have hi := congr_fun heq i; simp only [Pi.add_apply] at hi
          exact add_right_cancel (b := a.1 i) (by simpa [zero_add] using hi.symm))
        simp [compFrameVec_apply, hne]
      · simp [compDiagUnitVec, hab]
    simp [projCompFrameVec, inner_sub_left, inner_smul_left,
      inner_compFrameVec_eq_zero_of_ne A hxx' z z', hdiag]
  · by_cases hx'0 : x' = 0
    · subst hx'0
      rw [projCompFrameVec_eq_of_ne_zero A hx0 z]
      have hdiag : ⟪compFrameVec A x z, compDiagUnitVec A⟫_ℂ = 0 := by
        rw [← inner_conj_symm]
        have h0 : ⟪compDiagUnitVec A, compFrameVec A x z⟫_ℂ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
          by_cases hab : a = b
          · subst hab
            have hne : a.1 ≠ x + a.1 := fun heq ↦ hx0 (by
              ext i; have hi := congr_fun heq i; simp only [Pi.add_apply] at hi
              exact add_right_cancel (b := a.1 i) (by simpa [zero_add] using hi.symm))
            simp [compFrameVec_apply, hne]
          · simp [compDiagUnitVec, hab]
        simp [h0]
      simp [projCompFrameVec, inner_sub_right, inner_smul_right,
        inner_compFrameVec_eq_zero_of_ne A hxx' z z', hdiag]
    · rw [projCompFrameVec_eq_of_ne_zero A hx0 z, projCompFrameVec_eq_of_ne_zero A hx'0 z']
      exact inner_compFrameVec_eq_zero_of_ne A hxx' z z'

/-- Helper: pairwise-orthogonal submodules have additive `finrank` on their finite supremum. -/
private theorem finrank_iSup_of_pairwise_orthogonal {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (W : ι → Submodule ℂ E)
    (hortho : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0) :
    Module.finrank ℂ (⨆ i : ι, W i : Submodule ℂ E) = ∑ i : ι, Module.finrank ℂ (W i) := by
  classical
  have hfinset : ∀ s : Finset ι,
      Module.finrank ℂ (s.sup W : Submodule ℂ E) = ∑ i ∈ s, Module.finrank ℂ (W i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have hinf : W a ⊓ t.sup W = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        rcases Submodule.mem_inf.mp hx with ⟨hxa, hxt⟩
        have hx_perp : ∀ (u : Finset ι), a ∉ u → ∀ v ∈ u.sup W, ⟪x, v⟫_ℂ = 0 := by
          intro u
          induction u using Finset.induction_on with
          | empty =>
            intro _ v hv
            simp only [Finset.sup_empty, Submodule.mem_bot] at hv
            rw [hv, inner_zero_right]
          | @insert b u' hb ihu =>
            intro hau v hv
            have hba : a ≠ b := fun h ↦ hau (h ▸ Finset.mem_insert_self b u')
            have hau' : a ∉ u' := fun h ↦ hau (Finset.mem_insert_of_mem h)
            rw [Finset.sup_insert, Submodule.mem_sup] at hv
            rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
            rw [inner_add_right, hortho a b hba x hxa v₁ hv₁, ihu hau' v₂ hv₂, add_zero]
        exact inner_self_eq_zero.mp (hx_perp t ha x hxt)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W a) (t.sup W)
      rw [hinf, finrank_bot, add_zero, ih] at hadd
      exact hadd
  have huniv : (Finset.univ : Finset ι).sup W = ⨆ i : ι, W i := Finset.sup_univ_eq_iSup W
  rw [← huniv]
  exact hfinset Finset.univ

/-- **Block rank additivity (`main.tex:639`)**:
`rank({|v_{x,z}⟩ : (x,z) ∈ S}) = ∑_x rank({|v_{x,z}⟩ : (x,z) ∈ S_x})`. -/
theorem finrank_span_compFrameVec_eq_sum {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (S : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    Module.finrank ℂ (Submodule.span ℂ
        (Set.range fun p : S ↦ compFrameVec A p.1.1 p.1.2)) =
      ∑ x : Fin n → ZMod 2,
        Module.finrank ℂ (Submodule.span ℂ
          (Set.range fun p : S.filter (fun q ↦ q.1 = x) ↦ compFrameVec A x p.1.2)) := by
  let W : (Fin n → ZMod 2) → Submodule ℂ (EuclideanSpace ℂ (A × A)) := fun x ↦
    Submodule.span ℂ (Set.range fun p : S.filter (fun q ↦ q.1 = x) ↦ compFrameVec A x p.1.2)
  have hsup : Submodule.span ℂ (Set.range fun p : S ↦ compFrameVec A p.1.1 p.1.2) =
      ⨆ x : Fin n → ZMod 2, W x := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨x, z⟩, hmem⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem x ?_
      exact Submodule.subset_span ⟨⟨(x, z), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩, rfl⟩
    · refine iSup_le fun x ↦ ?_
      rw [Submodule.span_le]
      rintro _ ⟨⟨⟨x', z⟩, hmem⟩, rfl⟩
      have hx' : x' = x := (Finset.mem_filter.mp hmem).2
      subst hx'
      exact Submodule.subset_span ⟨⟨(x', z), (Finset.mem_filter.mp hmem).1⟩, rfl⟩
  rw [hsup]
  refine finrank_iSup_of_pairwise_orthogonal W fun x x' hxx' u hu v hv ↦ ?_
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨⟨⟨_, z⟩, _⟩, rfl⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨⟨⟨_, z'⟩, _⟩, rfl⟩
      exact inner_compFrameVec_eq_zero_of_ne A hxx' z z'
    | zero => exact inner_zero_right _
    | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_right, h1, mul_zero]
  | zero => exact inner_zero_left _
  | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
  | smul c _ _ h1 => rw [inner_smul_left, h1, mul_zero]

/-- **Projected block rank decomposition (`main.tex:649-650`)**:
`rank({|ṽ_{x,z}⟩ : (x,z) ∈ S}) = ∑_{x ≠ 0} rank({|v_{x,z}⟩ : (x,z) ∈ S_x}) +
rank({|ṽ_{0,z}⟩ : (0,z) ∈ S_0})`. -/
theorem finrank_span_projCompFrameVec_eq_sum {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (S : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    Module.finrank ℂ (Submodule.span ℂ
        (Set.range fun p : S ↦ projCompFrameVec A p.1.1 p.1.2)) =
      (∑ x ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
          Module.finrank ℂ (Submodule.span ℂ
            (Set.range fun p : S.filter (fun q ↦ q.1 = x) ↦ compFrameVec A x p.1.2))) +
        Module.finrank ℂ (Submodule.span ℂ
          (Set.range fun p : S.filter (fun q ↦ q.1 = 0) ↦ projCompFrameVec A 0 p.1.2)) := by
  let W : (Fin n → ZMod 2) → Submodule ℂ (EuclideanSpace ℂ (A × A)) := fun x ↦
    Submodule.span ℂ (Set.range fun p : S.filter (fun q ↦ q.1 = x) ↦ projCompFrameVec A x p.1.2)
  have hsup : Submodule.span ℂ (Set.range fun p : S ↦ projCompFrameVec A p.1.1 p.1.2) =
      ⨆ x : Fin n → ZMod 2, W x := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨x, z⟩, hmem⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem x ?_
      exact Submodule.subset_span ⟨⟨(x, z), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩, rfl⟩
    · refine iSup_le fun x ↦ ?_
      rw [Submodule.span_le]
      rintro _ ⟨⟨⟨x', z⟩, hmem⟩, rfl⟩
      have hx' : x' = x := (Finset.mem_filter.mp hmem).2
      subst hx'
      exact Submodule.subset_span ⟨⟨(x', z), (Finset.mem_filter.mp hmem).1⟩, rfl⟩
  rw [hsup, finrank_iSup_of_pairwise_orthogonal W]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2)), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hW : W x = Submodule.span ℂ
        (Set.range fun p : S.filter (fun q ↦ q.1 = x) ↦ compFrameVec A x p.1.2) := by
      dsimp only [W]
      congr 1
      congr 1
      funext p
      exact projCompFrameVec_eq_of_ne_zero A hx0 p.1.2
    rw [hW]
  · intro x x' hxx' u hu v hv
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨⟨⟨_, z⟩, _⟩, rfl⟩
      induction hv using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨⟨⟨_, z'⟩, _⟩, rfl⟩
        exact inner_projCompFrameVec_eq_zero_of_ne A hxx' z z'
      | zero => exact inner_zero_right _
      | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
      | smul c _ _ h1 => rw [inner_smul_right, h1, mul_zero]
    | zero => exact inner_zero_left _
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_left, h1, mul_zero]

/-! ### Section 3: Character orthogonality and Appendix E Lemma (`main.tex:664-692`) -/

/-- **Character orthogonality on `𝔽₂ⁿ`** (`main.tex:665`):
`∑_{z ∈ 𝔽₂ⁿ} (-1)^{z · a₁} (-1)^{z · a₂} = 2^n δ_{a₁, a₂}`. -/
theorem sum_neg_one_pow_bitDot_mul {n : ℕ} (a₁ a₂ : Fin n → ZMod 2) :
    ∑ z : Fin n → ZMod 2, ((-1 : ℂ) ^ bitDot z a₁) * ((-1 : ℂ) ^ bitDot z a₂) =
      if a₁ = a₂ then (2 ^ n : ℂ) else 0 := by
  let g : Fin n → ZMod 2 → ℂ := fun i zi ↦
    (-1 : ℂ) ^ (if zi ≠ 0 ∧ a₁ i ≠ 0 then 1 else 0) *
      (-1 : ℂ) ^ (if zi ≠ 0 ∧ a₂ i ≠ 0 then 1 else 0)
  have hterm (z : Fin n → ZMod 2) :
      ((-1 : ℂ) ^ bitDot z a₁) * ((-1 : ℂ) ^ bitDot z a₂) = ∏ i : Fin n, g i (z i) := by
    simp only [g]
    rw [bitDot_eq_sum_ite, bitDot_eq_sum_ite, Finset.prod_mul_distrib,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsum2 (f : ZMod 2 → ℂ) : ∑ zi : ZMod 2, f zi = f 0 + f 1 := Fin.sum_univ_two f
  have hcoord (i : Fin n) :
      ∑ zi : ZMod 2, g i zi = if a₁ i = a₂ i then (2 : ℂ) else 0 := by
    rw [hsum2]
    dsimp only [g]
    rcases zmod2_cases (a₁ i) with h1 | h1 <;>
      rcases zmod2_cases (a₂ i) with h2 | h2 <;>
      simp [h1, h2] <;> norm_num
  simp_rw [hcoord]
  by_cases h : a₁ = a₂
  · subst h
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, a₁ i ≠ a₂ i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi)

/-- **Appendix E Lemma (`main.tex:673-678`) — explicit threshold**:
Let `A ⊆ 𝔽₂ⁿ`, `x ∈ A + A`, `0 < η ≤ 1`, and `N > 2 |A| log(2 |A| / η)`. If `z_1, ..., z_N`
are sampled i.i.d. uniformly from `𝔽₂ⁿ`, then with probability at least `1 - η`,
`rank({|v_{x, z_k}⟩}_{k=1}^N) = |A ∩ (A + x)|`. -/
theorem computational_basis_block_full_rank {n : ℕ}
    (A : Finset (Fin n → ZMod 2)) {x : Fin n → ZMod 2} (hx : x ∈ sumset A)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {N : ℕ}
    (hN : 2 * (A.card : ℝ) * Real.log (2 * (A.card : ℝ) / η) < (N : ℝ)) :
    1 - η ≤ (uniformTupleMeasure (Fin n → ZMod 2) N).real
        {ω | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin N ↦ compFrameVec A x (ω k))) =
          (A ∩ shiftedSet A x).card} := by
  let B := A ∩ shiftedSet A x
  set r := B.card
  have hB_ne : B.Nonempty := mem_sumset_iff_inter_nonempty.mp hx
  have hr1 : 1 ≤ r := hB_ne.card_pos
  have hr_le : r ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  let e : Fin r ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  -- Coordinate vector `vecOf z ∈ ℂ^r` encoding the nonzero support of `compFrameVec A x z`.
  let vecOf : (Fin n → ZMod 2) → EuclideanSpace ℂ (Fin r) := fun z ↦
    WithLp.toLp 2 fun j ↦ Complex.I ^ bitDot x z * (-1 : ℂ) ^ bitDot z ((e j).1 + x)
  let v : Fin N → (Fin N → (Fin n → ZMod 2)) → EuclideanSpace ℂ (Fin r) := fun k ω ↦ vecOf (ω k)
  have : DiscreteMeasurableSpace (Fin n → ZMod 2) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hvecOf_meas : Measurable vecOf := measurable_of_countable vecOf
  have hv_meas (k : Fin N) : Measurable (v k) := hvecOf_meas.comp (measurable_pi_apply k)
  have hv_indep : iIndepFun v (uniformTupleMeasure (Fin n → ZMod 2) N) :=
    (iIndepFun_eval_uniformTupleMeasure (Fin n → ZMod 2) N).comp
      (fun _ ↦ vecOf) (fun _ ↦ hvecOf_meas)
  -- Isotropy from `sum_neg_one_pow_bitDot_mul` (`main.tex:665, 683`).
  have hv_iso (k : Fin N) :
      ∫ ω, Matrix.vecMulVec (v k ω).ofLp (star (v k ω).ofLp)
        ∂uniformTupleMeasure (Fin n → ZMod 2) N = 1 := by
    dsimp only [v]
    rw [integral_eval_uniformTupleMeasure N k
      (fun z ↦ Matrix.vecMulVec (vecOf z).ofLp (star (vecOf z).ofLp))]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.one_apply]
    have hterm (z : Fin n → ZMod 2) :
        (vecOf z).ofLp i * star ((vecOf z).ofLp j) =
          ((-1 : ℂ) ^ bitDot z ((e i).1 + x)) * ((-1 : ℂ) ^ bitDot z ((e j).1 + x)) := by
      simp only [vecOf, star_mul, star_pow, Complex.star_def, Complex.conj_I, map_neg, map_one]
      have hI : Complex.I ^ bitDot x z * (-Complex.I) ^ bitDot x z = 1 := by
        rw [← mul_pow]; simp
      calc
        Complex.I ^ bitDot x z * (-1 : ℂ) ^ bitDot z ((e i).1 + x) *
            ((-1 : ℂ) ^ bitDot z ((e j).1 + x) * (-Complex.I) ^ bitDot x z)
          = (Complex.I ^ bitDot x z * (-Complex.I) ^ bitDot x z) *
              ((-1 : ℂ) ^ bitDot z ((e i).1 + x) * (-1 : ℂ) ^ bitDot z ((e j).1 + x)) := by ring
        _ = _ := by rw [hI, one_mul]
    simp_rw [hterm]
    rw [sum_neg_one_pow_bitDot_mul]
    have hiff : (e i).1 + x = (e j).1 + x ↔ i = j := by
      constructor
      · intro h; exact e.injective (Subtype.ext (add_right_cancel h))
      · rintro rfl; rfl
    rw [if_congr hiff rfl rfl]
    have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcard, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    split_ifs
    · exact inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)
    · rw [mul_zero]
  -- Norm bound `‖v k ω‖ ≤ √|A|` (`main.tex:687-689`).
  have hv_norm (k : Fin N) :
      ∀ᵐ ω ∂uniformTupleMeasure (Fin n → ZMod 2) N, ‖v k ω‖ ≤ Real.sqrt (A.card : ℝ) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hsq : ‖v k ω‖ ^ 2 = (r : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, vecOf, norm_pow]
    exact (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr
      (hsq.le.trans (by exact_mod_cast hr_le))
  -- Threshold comparison `2 |A| log(2 r / η) ≤ 2 |A| log(2 |A| / η) < N`.
  have hN' : 2 * (A.card : ℝ) * Real.log (2 * (r : ℝ) / η) < (N : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hlog : Real.log (2 * (r : ℝ) / η) ≤ Real.log (2 * (A.card : ℝ) / η) := by
      have hr_leR : (r : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hr_le
      exact Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hη0.le)
    have hmul : 2 * (A.card : ℝ) * Real.log (2 * (r : ℝ) / η) ≤
        2 * (A.card : ℝ) * Real.log (2 * (A.card : ℝ) / η) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  have hmain := isotropic_sample_full_rank hr1 (Nat.cast_nonneg A.card) hη0 hη1
    hv_meas hv_indep hv_iso hv_norm hN'
  -- Embed `ℂ^r` injectively into `ℂ^{A × A}` mapping `vecOf z ↦ compFrameVec A x z`.
  let emb : EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (A × A) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun p ↦
        if h : p.1.1 = x + p.2.1 then
          u.ofLp (e.symm ⟨p.1.1, Finset.mem_inter.mpr ⟨p.1.2,
            mem_shiftedSet_iff.mpr (by
              have : p.1.1 + x = p.2.1 := by rw [h, add_comm x p.2.1, zmod2_vec_add_cancel]
              rw [this]; exact p.2.2)⟩⟩)
        else 0
      map_add' := fun u w ↦ by
        ext p
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext p
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hemb_inj : Function.Injective emb := by
    intro u w huw
    ext j
    have ha : (e j).1 ∈ A := (Finset.mem_inter.mp (e j).2).1
    have hb : (e j).1 + x ∈ A := mem_shiftedSet_iff.mp (Finset.mem_inter.mp (e j).2).2
    have hrel : (e j).1 = x + ((e j).1 + x) := by
      rw [← add_assoc, add_comm x (e j).1, zmod2_vec_add_cancel]
    have hpt := congr_arg (fun y : EuclideanSpace ℂ (A × A) ↦
      y.ofLp (⟨(e j).1, ha⟩, ⟨(e j).1 + x, hb⟩)) huw
    dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk] at hpt
    rw [dite_eq_left_of_eq_true (eq_true hrel), dite_eq_left_of_eq_true (eq_true hrel)] at hpt
    simpa [Equiv.symm_apply_apply] using hpt
  have hemb_vecOf (z : Fin n → ZMod 2) : emb (vecOf z) = compFrameVec A x z := by
    ext ⟨a, b⟩
    rw [compFrameVec_apply]
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · simp only [vecOf, Equiv.apply_symm_apply]
      have hba : a.1 + x = b.1 := by rw [h, add_comm x b.1, zmod2_vec_add_cancel]
      rw [hba]
    · rfl
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  have hmap : (Submodule.span ℂ (Set.range fun k : Fin N ↦ v k ω)).map emb =
      Submodule.span ℂ (Set.range fun k : Fin N ↦ compFrameVec A x (ω k)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1; ext k; simp [Function.comp_def, v, hemb_vecOf]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin N ↦ v k ω)) = r at hω
  change Module.finrank ℂ
    (Submodule.span ℂ (Set.range fun k : Fin N ↦ compFrameVec A x (ω k))) = r
  rw [← hmap, finrank_map_of_injective emb hemb_inj]
  exact hω

/-- **Appendix E Lemma (`main.tex:673-678`) — `O(χ log(χ / η))` specialization for `|A| ≥ 2`**:
when `2 ≤ |A|`, `N > 4 |A| log(|A| / η)` suffices for full block rank with probability `≥ 1 - η`. -/
theorem computational_basis_block_full_rank_of_two_le {n : ℕ}
    (A : Finset (Fin n → ZMod 2)) (hA : 2 ≤ A.card)
    {x : Fin n → ZMod 2} (hx : x ∈ sumset A)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {N : ℕ}
    (hN : 4 * (A.card : ℝ) * Real.log ((A.card : ℝ) / η) < (N : ℝ)) :
    1 - η ≤ (uniformTupleMeasure (Fin n → ZMod 2) N).real
        {ω | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin N ↦ compFrameVec A x (ω k))) =
          (A ∩ shiftedSet A x).card} := by
  have h2le : (2 : ℝ) ≤ (A.card : ℝ) / η := by
    rw [le_div_iff₀ hη0]
    have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
    nlinarith
  have hlog : Real.log (2 * (A.card : ℝ) / η) ≤ 2 * Real.log ((A.card : ℝ) / η) := by
    rw [mul_div_assoc, Real.log_mul two_ne_zero (div_pos (by positivity) hη0).ne']
    have := Real.log_le_log two_pos h2le
    linarith
  have hN' : 2 * (A.card : ℝ) * Real.log (2 * (A.card : ℝ) / η) < (N : ℝ) := by
    have : 2 * (A.card : ℝ) * Real.log (2 * (A.card : ℝ) / η) ≤
        4 * (A.card : ℝ) * Real.log ((A.card : ℝ) / η) := by nlinarith
    linarith
  exact computational_basis_block_full_rank A hx hη0 hη1 hN'

/-- **Projected `x = 0` block (`main.tex:692`)**:
for `2 ≤ |A|`, `0 < η ≤ 1`, and `N > 2 |A| log(2 |A| / η)`, sampling `N` uniform `Z`-strings
achieves `rank({|ṽ_{0, z_k}⟩}) = |A| - 1` with probability at least `1 - η`. -/
theorem computational_basis_zero_block_full_rank {n : ℕ}
    (A : Finset (Fin n → ZMod 2)) (hA : 2 ≤ A.card)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {N : ℕ}
    (hN : 2 * (A.card : ℝ) * Real.log (2 * (A.card : ℝ) / η) < (N : ℝ)) :
    1 - η ≤ (uniformTupleMeasure (Fin n → ZMod 2) N).real
        {ω | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin N ↦ projCompFrameVec A 0 (ω k))) =
          A.card - 1} := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  -- Embed the `|A|`-dimensional diagonal subspace into `ℂ^{A × A}`.
  let diagEmbLin : EuclideanSpace ℂ (Fin A.card) →ₗ[ℂ] EuclideanSpace ℂ (A × A) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun p ↦ if p.1 = p.2 then u.ofLp (eA.symm p.1) else 0
      map_add' := fun u w ↦ by
        ext p
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext p
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let diagEmb : EuclideanSpace ℂ (Fin A.card) →ₗᵢ[ℂ] EuclideanSpace ℂ (A × A) :=
    { toLinearMap := diagEmbLin
      norm_map' := fun u ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have hinner (a : A) :
            ∑ b : A, ‖(diagEmbLin u).ofLp (a, b)‖ ^ 2 =
              ‖u.ofLp (eA.symm a)‖ ^ 2 := by
          rw [Finset.sum_eq_single a]
          · simp [diagEmbLin]
          · intro b _ hba; simp [diagEmbLin, Ne.symm hba]
          · intro h; exact absurd (Finset.mem_univ a) h
        simp_rw [hinner]
        exact Fintype.sum_equiv eA.symm
          (fun a ↦ ‖u.ofLp (eA.symm a)‖ ^ 2) (fun i ↦ ‖u.ofLp i‖ ^ 2) (fun _ ↦ rfl) }
  let uI : EuclideanSpace ℂ (Fin A.card) :=
    WithLp.toLp 2 fun _ ↦ ((Real.sqrt A.card : ℝ) : ℂ)⁻¹
  have huI_map : diagEmb uI = compDiagUnitVec A := by
    ext ⟨a, b⟩; simp [diagEmb, diagEmbLin, uI, compDiagUnitVec]
  have huI_norm : ‖uI‖ = 1 := by
    rw [← diagEmb.norm_map, huI_map, norm_compDiagUnitVec hAne]
  have hW_fin : Module.finrank ℂ (ℂ ∙ uI)ᗮ = A.card - 1 := by
    have hne : uI ≠ 0 := by intro h0; rw [h0, norm_zero] at huI_norm; norm_num at huI_norm
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ uI)
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hadd
    omega
  let bW : OrthonormalBasis (Fin (A.card - 1)) ℂ (ℂ ∙ uI)ᗮ :=
    (stdOrthonormalBasis ℂ (ℂ ∙ uI)ᗮ).reindex (finCongr hW_fin)
  let rawVec : (Fin n → ZMod 2) → EuclideanSpace ℂ (Fin A.card) := fun z ↦
    WithLp.toLp 2 fun i ↦ (-1 : ℂ) ^ bitDot z (eA i).1
  have hraw_map (z : Fin n → ZMod 2) : diagEmb (rawVec z) = compFrameVec A 0 z := by
    ext ⟨a, b⟩
    rw [compFrameVec_apply]
    simp only [diagEmb, diagEmbLin, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rawVec,
      zero_add, bitDot_zero_left, pow_zero, one_mul]
    by_cases hab : a = b
    · subst hab; simp [Equiv.apply_symm_apply]
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp [hab, hne]
  let projRaw : (Fin n → ZMod 2) → EuclideanSpace ℂ (Fin A.card) := fun z ↦
    rawVec z - ⟪uI, rawVec z⟫_ℂ • uI
  have hprojRaw_mem (z : Fin n → ZMod 2) : projRaw z ∈ (ℂ ∙ uI)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← inner_conj_symm]
    have h0 : ⟪uI, projRaw z⟫_ℂ = 0 := by
      simp [projRaw, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, huI_norm]
    simp [h0]
  have hprojRaw_map (z : Fin n → ZMod 2) : diagEmb (projRaw z) = projCompFrameVec A 0 z := by
    simp only [projRaw, projCompFrameVec, map_sub, map_smul, hraw_map, huI_map]
    rw [← diagEmb.inner_map_map, huI_map, hraw_map]
  let vecOf : (Fin n → ZMod 2) → EuclideanSpace ℂ (Fin (A.card - 1)) := fun z ↦
    bW.repr ⟨projRaw z, hprojRaw_mem z⟩
  let v : Fin N → (Fin N → (Fin n → ZMod 2)) → EuclideanSpace ℂ (Fin (A.card - 1)) :=
    fun k ω ↦ vecOf (ω k)
  have : DiscreteMeasurableSpace (Fin n → ZMod 2) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hvecOf_meas : Measurable vecOf := measurable_of_countable vecOf
  have hv_meas (k : Fin N) : Measurable (v k) := hvecOf_meas.comp (measurable_pi_apply k)
  have hv_indep : iIndepFun v (uniformTupleMeasure (Fin n → ZMod 2) N) :=
    (iIndepFun_eval_uniformTupleMeasure (Fin n → ZMod 2) N).comp
      (fun _ ↦ vecOf) (fun _ ↦ hvecOf_meas)
  -- Isotropy on `(ℂ ∙ uI)ᗮ`: for `r, s`, `⟪bW r, projRaw z⟫ = ⟪bW r, rawVec z⟫`.
  have hinner_proj (r : Fin (A.card - 1)) (z : Fin n → ZMod 2) :
      ⟪(bW r : EuclideanSpace ℂ (Fin A.card)), projRaw z⟫_ℂ =
        ⟪(bW r : EuclideanSpace ℂ (Fin A.card)), rawVec z⟫_ℂ := by
    have hperp : ⟪(bW r : EuclideanSpace ℂ (Fin A.card)), uI⟫_ℂ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW r).2
    simp [projRaw, inner_sub_right, inner_smul_right, hperp]
  have hv_iso (k : Fin N) :
      ∫ ω, Matrix.vecMulVec (v k ω).ofLp (star (v k ω).ofLp)
        ∂uniformTupleMeasure (Fin n → ZMod 2) N = 1 := by
    dsimp only [v]
    rw [integral_eval_uniformTupleMeasure N k
      (fun z ↦ Matrix.vecMulVec (vecOf z).ofLp (star (vecOf z).ofLp))]
    ext r s
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.one_apply]
    have hterm (z : Fin n → ZMod 2) :
        (vecOf z).ofLp r * star ((vecOf z).ofLp s) =
          ∑ i : Fin A.card, ∑ j : Fin A.card,
            (star ((bW r : EuclideanSpace ℂ (Fin A.card)).ofLp i) *
              (bW s : EuclideanSpace ℂ (Fin A.card)).ofLp j) *
              ((-1 : ℂ) ^ bitDot z (eA i).1 * (-1 : ℂ) ^ bitDot z (eA j).1) := by
      have hr : (vecOf z).ofLp r = ⟪(bW r : EuclideanSpace ℂ (Fin A.card)), rawVec z⟫_ℂ := by
        simpa [vecOf, bW.repr_apply_apply, Submodule.coe_inner] using hinner_proj r z
      have hs : star ((vecOf z).ofLp s) = ⟪rawVec z, (bW s : EuclideanSpace ℂ (Fin A.card))⟫_ℂ := by
        rw [← inner_conj_symm]
        have hs0 : (vecOf z).ofLp s = ⟪(bW s : EuclideanSpace ℂ (Fin A.card)), rawVec z⟫_ℂ := by
          simpa [vecOf, bW.repr_apply_apply, Submodule.coe_inner] using hinner_proj s z
        rw [hs0]; rfl
      rw [hr, hs, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, rawVec, Pi.star_apply, star_pow, star_neg, star_one,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap :
        ∑ i : Fin A.card, ∑ z : Fin n → ZMod 2, ∑ j : Fin A.card,
            (star ((bW r : EuclideanSpace ℂ (Fin A.card)).ofLp i) *
              (bW s : EuclideanSpace ℂ (Fin A.card)).ofLp j) *
              ((-1 : ℂ) ^ bitDot z (eA i).1 * (-1 : ℂ) ^ bitDot z (eA j).1) =
          ∑ i : Fin A.card, ∑ j : Fin A.card,
            (star ((bW r : EuclideanSpace ℂ (Fin A.card)).ofLp i) *
              (bW s : EuclideanSpace ℂ (Fin A.card)).ofLp j) *
              ∑ z : Fin n → ZMod 2,
                ((-1 : ℂ) ^ bitDot z (eA i).1 * (-1 : ℂ) ^ bitDot z (eA j).1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hsum_ij :
        ∑ i : Fin A.card, ∑ j : Fin A.card,
            (star ((bW r : EuclideanSpace ℂ (Fin A.card)).ofLp i) *
              (bW s : EuclideanSpace ℂ (Fin A.card)).ofLp j) *
              ∑ z : Fin n → ZMod 2,
                ((-1 : ℂ) ^ bitDot z (eA i).1 * (-1 : ℂ) ^ bitDot z (eA j).1) =
          (2 ^ n : ℂ) * (if r = s then 1 else 0) := by
      have hinner_eq :
          ∑ i : Fin A.card, ∑ j : Fin A.card,
              (star ((bW r : EuclideanSpace ℂ (Fin A.card)).ofLp i) *
                (bW s : EuclideanSpace ℂ (Fin A.card)).ofLp j) *
                (if i = j then (2 ^ n : ℂ) else 0) =
            (2 ^ n : ℂ) * ⟪(bW r : EuclideanSpace ℂ (Fin A.card)),
              (bW s : EuclideanSpace ℂ (Fin A.card))⟫_ℂ := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have heq_sum :
          ∑ i : Fin A.card, ∑ j : Fin A.card,
              (star ((bW r : EuclideanSpace ℂ (Fin A.card)).ofLp i) *
                (bW s : EuclideanSpace ℂ (Fin A.card)).ofLp j) *
                ∑ z : Fin n → ZMod 2,
                  ((-1 : ℂ) ^ bitDot z (eA i).1 * (-1 : ℂ) ^ bitDot z (eA j).1) =
            ∑ i : Fin A.card, ∑ j : Fin A.card,
              (star ((bW r : EuclideanSpace ℂ (Fin A.card)).ofLp i) *
                (bW s : EuclideanSpace ℂ (Fin A.card)).ofLp j) *
                (if i = j then (2 ^ n : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_neg_one_pow_bitDot_mul]
        have hiff : (eA i).1 = (eA j).1 ↔ i = j :=
          ⟨fun h ↦ eA.injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
        rw [if_congr hiff rfl rfl]
      rw [heq_sum, hinner_eq]
      have hortho : ⟪(bW r : EuclideanSpace ℂ (Fin A.card)),
          (bW s : EuclideanSpace ℂ (Fin A.card))⟫_ℂ = if r = s then 1 else 0 := by
        simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp bW.orthonormal r s
      rw [hortho]
    rw [hsum_ij]
    have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcard, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), one_mul]
  -- Norm bound `‖vecOf z‖² ≤ ‖rawVec z‖² = |A|`.
  have hv_norm (k : Fin N) :
      ∀ᵐ ω ∂uniformTupleMeasure (Fin n → ZMod 2) N, ‖v k ω‖ ≤ Real.sqrt (A.card : ℝ) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hsq : ‖v k ω‖ ^ 2 ≤ (A.card : ℝ) := by
      have h1 : ‖v k ω‖ = ‖projRaw (ω k)‖ := by
        dsimp [v, vecOf]; exact LinearIsometryEquiv.norm_map _ _
      rw [h1]
      have hpyth : ‖projRaw (ω k)‖ ^ 2 + ‖⟪uI, rawVec (ω k)⟫_ℂ • uI‖ ^ 2 =
          ‖rawVec (ω k)‖ ^ 2 := by
        have hperp : ⟪projRaw (ω k), ⟪uI, rawVec (ω k)⟫_ℂ • uI⟫_ℂ = 0 := by
          rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp
            (hprojRaw_mem (ω k)), mul_zero]
        have hadd : projRaw (ω k) + ⟪uI, rawVec (ω k)⟫_ℂ • uI = rawVec (ω k) :=
          sub_add_cancel _ _
        simp only [sq]
        conv_rhs => rw [← hadd]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp]
      have hraw_sq : ‖rawVec (ω k)‖ ^ 2 = (A.card : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]; simp [rawVec, norm_pow]
      nlinarith [sq_nonneg ‖⟪uI, rawVec (ω k)⟫_ℂ • uI‖]
    exact (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr hsq
  have hN' : 2 * (A.card : ℝ) * Real.log (2 * ((A.card - 1 : ℕ) : ℝ) / η) < (N : ℝ) := by
    have hpos : (0 : ℝ) < ((A.card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A.card - 1)
    have hle : ((A.card - 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.sub_le A.card 1
    have hlog : Real.log (2 * ((A.card - 1 : ℕ) : ℝ) / η) ≤ Real.log (2 * (A.card : ℝ) / η) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hη0.le)
    have hmul : 2 * (A.card : ℝ) * Real.log (2 * ((A.card - 1 : ℕ) : ℝ) / η) ≤
        2 * (A.card : ℝ) * Real.log (2 * (A.card : ℝ) / η) :=
      mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * (A.card : ℝ) by positivity)
    linarith
  have hmain := isotropic_sample_full_rank (by omega : 1 ≤ A.card - 1)
    (Nat.cast_nonneg A.card) hη0 hη1 hv_meas hv_indep hv_iso hv_norm hN'
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  let S₀ : Submodule ℂ (ℂ ∙ uI)ᗮ := Submodule.span ℂ
    (Set.range fun k : Fin N ↦ (⟨projRaw (ω k), hprojRaw_mem (ω k)⟩ : (ℂ ∙ uI)ᗮ))
  let g : (ℂ ∙ uI)ᗮ →ₗ[ℂ] EuclideanSpace ℂ (A × A) := diagEmb.toLinearMap.comp (ℂ ∙ uI)ᗮ.subtype
  have hg_inj : Function.Injective g := diagEmb.injective.comp Subtype.val_injective
  have hmap1 : S₀.map bW.repr.toLinearMap = Submodule.span ℂ (Set.range fun k : Fin N ↦ v k ω) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hmap2 : S₀.map g =
      Submodule.span ℂ (Set.range fun k : Fin N ↦ projCompFrameVec A 0 (ω k)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    congr 1
    funext k
    exact hprojRaw_map (ω k)
  change Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin N ↦ v k ω)) = A.card - 1 at hω
  change Module.finrank ℂ
    (Submodule.span ℂ (Set.range fun k : Fin N ↦ projCompFrameVec A 0 (ω k))) = A.card - 1
  rw [← hmap2, finrank_map_of_injective g hg_inj S₀,
    ← finrank_map_of_injective bW.repr.toLinearMap bW.repr.injective S₀, hmap1]
  exact hω

/-! ### Section 4: Exact Worst-Case Coherence `μ₀ = d χ` (`main.tex:301`) -/

/-- **Worst-case coherence sharpness (`main.tex:301`)**:
for any `n ≥ 1` and any subset `A ⊆ 𝔽₂ⁿ` enumerated by `e : Fin A.card ≃ A`, the
computational-basis Schmidt vectors `l i = |e i⟩` attain the exact maximum coherence
`muZero (pauliWeyl n) (0, 0) l = 2^n * |A|`. -/
theorem muZero_computational_basis_eq {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (Fin n → ZMod 2))
    (e : Fin A.card ≃ A) :
    muZero (fun pq : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ pauliWeyl n pq.1 pq.2) (0, 0)
        (fun i ↦ Cslib.Quantum.ket (e i).1) = (2 ^ n : ℝ) * (A.card : ℝ) := by
  let l : Fin A.card → EuclideanSpace ℂ (Fin n → ZMod 2) := fun i ↦ Cslib.Quantum.ket (e i).1
  have hl : Orthonormal ℂ l := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [l, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Cslib.Quantum.ket_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (e i).1]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases h1 : b = (e i).1
      · simp [h1, hij]
      · simp [h1]
  have hle :
      muZero (fun pq : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ pauliWeyl n pq.1 pq.2) (0, 0) l ≤
      (2 ^ n : ℝ) * (A.card : ℝ) := by
    have h := muZero_le_card_mul_chi
      (P := fun pq : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ pauliWeyl n pq.1 pq.2)
      (idIdx := (0, 0)) (fun pq ↦ pauliWeyl_mem_unitaryGroup n pq.1 pq.2) hl
    simpa [Fintype.card_pi, ZMod.card] using h
  -- Lower bound: witness the non-identity `Z`-type Pauli `W_{0, z₁}` with `z₁ = fun _ ↦ 1`.
  let z₁ : Fin n → ZMod 2 := fun _ ↦ 1
  have hz₁_ne : ((0 : Fin n → ZMod 2), z₁) ≠ (0, 0) := by
    intro h
    have h0 := congr_fun (Prod.mk.inj h).2 ⟨0, hn⟩
    simp [z₁] at h0
  have hge : (2 ^ n : ℝ) * (A.card : ℝ) ≤
      muZero (fun pq : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ pauliWeyl n pq.1 pq.2) (0, 0) l := by
    have h1 := le_muZero
      (P := fun pq : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ pauliWeyl n pq.1 pq.2)
      (0, 0) l hz₁_ne
    have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcard] at h1
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdiag_le :
        ∑ i : Fin A.card, ‖⟪l i, (pauliWeyl n 0 z₁).toEuclideanLin (l i)⟫_ℂ‖ ^ 2 ≤
          ∑ i : Fin A.card, ∑ j : Fin A.card,
            ‖⟪l i, (pauliWeyl n 0 z₁).toEuclideanLin (l j)⟫_ℂ‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum
          (f := fun j ↦ ‖⟪l i, (pauliWeyl n 0 z₁).toEuclideanLin (l j)⟫_ℂ‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    refine le_trans ?_ hdiag_le
    have hterm (i : Fin A.card) :
        ‖⟪l i, (pauliWeyl n 0 z₁).toEuclideanLin (l i)⟫_ℂ‖ ^ 2 = 1 := by
      have hmul : (pauliWeyl n 0 z₁).toEuclideanLin (l i) =
          ((-1 : ℂ) ^ bitDot z₁ (e i).1) • l i := by
        ext a
        have h := congr_fun (pauliWeyl_mulVec_ket n 0 z₁ (e i).1) a
        simp only [l, Matrix.toLpLin_apply, zero_add, bitDot_zero_left, pow_zero, one_mul,
          Pi.smul_apply, smul_eq_mul] at h ⊢
        exact h
      rw [hmul, inner_smul_right, inner_self_eq_norm_sq_to_K, hl.1 i]
      simp [norm_pow]
    simp [hterm]
  exact le_antisymm hle hge

end Papers.arxiv_2601_11040
