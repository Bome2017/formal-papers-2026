module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "A certified lower
   bound on the quantum-capacity threshold of the depolarizing channel", arXiv:2608.15870,
   https://arxiv.org/abs/2608.15870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_15870.Channel

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Entropy

/-!
# Coherent Information, Monotonicity, Scope Remark, and LSD Capacity

This module formalizes Sections 3–4 of arXiv:2608.15870 ("A certified lower bound on the
quantum-capacity threshold of the depolarizing channel"):

- Canonical purification, coherent information `I_c(ρ, 𝒟_p^{⊗ n})` (in bits), purification
  invariance, and quantum data processing via `Cslib.Quantum.relativeEntropy_kraus_le`.
- Lemma 3 (`lem:monotone`): monotonicity of `p ↦ I_c(ρ, 𝒟_p^{⊗ n})` on `[0, 1/4]`, plus
  continuity on `[0, 1/3]`.
- Remark (`scope`): explicit single-qubit maximally mixed witness showing monotonicity fails
  on `[1/4, 1/3]`, with `I_c = 1 - H(1 - 3p, p, p, p)` rising from `-1` to `1 - log₂ 3`.
- The regularized coherent information (LSD quantum capacity) `Q(𝒟_p)` and capacity lower bound.
-/

public section

namespace Papers.arxiv_2608_15870

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

private lemma posSemidef_finset_sum {α ι : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PosSemidef.zero (n := ι) (R := ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma one_kronecker_sum {α κ ι : Type*} [DecidableEq κ] (s : Finset α)
    (f : α → Matrix ι ι ℂ) :
    (1 : Matrix κ κ ℂ) ⊗ₖ (∑ a ∈ s, f a) = ∑ a ∈ s, (1 : Matrix κ κ ℂ) ⊗ₖ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, kronecker_add, ih, Finset.sum_insert ha]

private lemma mul_pureState_conjTranspose {ι ι' : Type*} [Fintype ι]
    (A : Matrix ι' ι ℂ) (v : EuclideanSpace ℂ ι) :
    A * Cslib.Quantum.pureState v * Aᴴ =
      Cslib.Quantum.pureState (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
  ext i j
  simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, conjTranspose_apply,
    mulVec, dotProduct, Complex.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-! ### Canonical purification, coherent information, and purification invariance -/

/-- Canonical purification `|ψ_ρ⟩ = ∑_{i,j} (√ρ)_{j,i} |i⟩ ⊗ |j⟩` of a positive semidefinite
matrix `ρ`. -/
noncomputable def canonicalPurification {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p ↦ CFC.sqrt ρ p.2 p.1

/-- Tracing out the reference register of `|ψ_ρ⟩⟨ψ_ρ|` recovers `ρ`. -/
lemma partialTraceLeft_pureState_canonicalPurification {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState (canonicalPurification ρ)) = ρ := by
  have hsqrt_sa : (CFC.sqrt ρ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg ρ).isSelfAdjoint
  have hsqrt_sq : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  ext x y
  rw [Cslib.Quantum.partialTraceLeft_apply]
  have hterm (r : ι) :
      Cslib.Quantum.pureState (canonicalPurification ρ) (r, x) (r, y) =
        CFC.sqrt ρ x r * (CFC.sqrt ρ)ᴴ r y := by
    simp [Cslib.Quantum.pureState_apply, canonicalPurification, conjTranspose_apply]
  simp_rw [hterm]
  rw [← Matrix.mul_apply, hsqrt_sa.eq, hsqrt_sq]

/-- The canonical purification of a density matrix is a density matrix. -/
lemma isDensityMatrix_pureState_canonicalPurification {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState (canonicalPurification ρ)) := by
  refine ⟨Cslib.Quantum.posSemidef_pureState _, ?_⟩
  rw [← Cslib.Quantum.trace_partialTraceLeft,
    partialTraceLeft_pureState_canonicalPurification hρ.posSemidef, hρ.trace_eq_one]

/-- Coherent information `I_c(ρ, 𝒟_p^{⊗ n}) = S(𝒟_p^{⊗ n}(ρ)) - S((id ⊗ 𝒟_p^{⊗ n})(ψ_ρ))`
in bits. -/
noncomputable def depolarizingCoherentInfo (n : ℕ) (p : ℝ)
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy (depolarizingPower n p ρ) -
    Cslib.Quantum.vonNeumannEntropy
      (idTensorDepolarizingPower (Fin n → Fin 2) n p
        (Cslib.Quantum.pureState (canonicalPurification ρ)))

/-- Any two purifications of the same state yield the same joint entropy under any Kraus channel
`id ⊗ 𝒩`, and hence the same coherent information. -/
theorem vonNeumannEntropy_kraus_purification_eq {ι ι' κ₁ κ₂ α : Type*}
    [Fintype ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (s : Finset α) (K : α → Matrix ι' ι ℂ)
    (ψ₁ : EuclideanSpace ℂ (κ₁ × ι)) (ψ₂ : EuclideanSpace ℂ (κ₂ × ι))
    (heq : Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState ψ₁) =
      Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState ψ₂)) :
    Cslib.Quantum.vonNeumannEntropy
        (∑ a ∈ s, ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ K a) * Cslib.Quantum.pureState ψ₁ *
          ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ K a)ᴴ) =
      Cslib.Quantum.vonNeumannEntropy
        (∑ a ∈ s, ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ K a) * Cslib.Quantum.pureState ψ₂ *
          ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ K a)ᴴ) := by
  classical
  let M₁ : Matrix (κ₁ ⊕ κ₂) ι ℂ := Matrix.of fun r i ↦
    match r with
    | Sum.inl k => star (ψ₁.ofLp (k, i))
    | Sum.inr _ => 0
  let M₂ : Matrix (κ₁ ⊕ κ₂) ι ℂ := Matrix.of fun r i ↦
    match r with
    | Sum.inl _ => 0
    | Sum.inr k => star (ψ₂.ofLp (k, i))
  have hgram : M₁ᴴ * M₁ = M₂ᴴ * M₂ := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, M₁, M₂, of_apply,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_add, star_star]
    have h := congr_fun (congr_fun heq i) j
    simpa [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.pureState_apply] using h
  obtain ⟨U, hU, hUM⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq M₁ M₂ hgram
  let V₁ : Matrix ((κ₁ ⊕ κ₂) × ι') (κ₁ × ι') ℂ :=
    Matrix.of fun p q ↦ if p = (Sum.inl q.1, q.2) then 1 else 0
  let V₂ : Matrix ((κ₁ ⊕ κ₂) × ι') (κ₂ × ι') ℂ :=
    Matrix.of fun p q ↦ if p = (Sum.inr q.1, q.2) then 1 else 0
  have hV₁ : V₁ᴴ * V₁ = 1 := by
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, V₁, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Sum.inl p.1, p.2)]
    · by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (Sum.inl p.1, p.2) ≠ ((Sum.inl q.1 : κ₁ ⊕ κ₂), q.2) := by
          intro h
          have h1 : p.1 = q.1 := Sum.inl.inj (Prod.mk.inj h).1
          have h2 : p.2 = q.2 := (Prod.mk.inj h).2
          exact hpq (Prod.ext h1 h2)
        simp [hpq, hne]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV₂ : V₂ᴴ * V₂ = 1 := by
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, V₂, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Sum.inr p.1, p.2)]
    · by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (Sum.inr p.1, p.2) ≠ ((Sum.inr q.1 : κ₁ ⊕ κ₂), q.2) := by
          intro h
          have h1 : p.1 = q.1 := Sum.inr.inj (Prod.mk.inj h).1
          have h2 : p.2 = q.2 := (Prod.mk.inj h).2
          exact hpq (Prod.ext h1 h2)
        simp [hpq, hne]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Ω₁ := ∑ a ∈ s, ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ K a) * Cslib.Quantum.pureState ψ₁ *
    ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ K a)ᴴ
  let Ω₂ := ∑ a ∈ s, ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ K a) * Cslib.Quantum.pureState ψ₂ *
    ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ K a)ᴴ
  have hΩ₁_psd : Ω₁.PosSemidef :=
    posSemidef_finset_sum _ _ fun a _ ↦
      (Cslib.Quantum.posSemidef_pureState ψ₁).mul_mul_conjTranspose_same _
  have hΩ₂_psd : Ω₂.PosSemidef :=
    posSemidef_finset_sum _ _ fun a _ ↦
      (Cslib.Quantum.posSemidef_pureState ψ₂).mul_mul_conjTranspose_same _
  let Ubar : Matrix (κ₁ ⊕ κ₂) (κ₁ ⊕ κ₂) ℂ := U.map star
  have hUbar : Ubarᴴ * Ubar = 1 := by
    ext r c
    have hu := congr_fun (congr_fun (mem_unitaryGroup_iff'.mp hU) r) c
    have hstar := congrArg (starRingEnd ℂ) hu
    rw [Matrix.mul_apply, map_sum, Matrix.one_apply] at hstar
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum :
        (∑ x : κ₁ ⊕ κ₂, Ubarᴴ r x * Ubar x c) =
          ∑ x : κ₁ ⊕ κ₂, (starRingEnd ℂ) ((star U) r x * U x c) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change star (Ubar x r) * Ubar x c = (starRingEnd ℂ) (star (U x r) * U x c)
      simp [Ubar, map_mul]
    rw [hsum, hstar]
    by_cases hrc : r = c <;> simp [hrc]
  let W : Matrix ((κ₁ ⊕ κ₂) × ι') ((κ₁ ⊕ κ₂) × ι') ℂ := Ubar ⊗ₖ (1 : Matrix ι' ι' ℂ)
  have hW : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hUbar,
      Matrix.one_mul, one_kronecker_one]
  have hUvec (r : κ₁ ⊕ κ₂) (i : ι) :
      ∑ k : κ₁, Ubar r (Sum.inl k) * ψ₁.ofLp (k, i) =
        match r with
        | Sum.inl _ => 0
        | Sum.inr k => ψ₂.ofLp (k, i) := by
    have hm := congrArg (starRingEnd ℂ) (congr_fun (congr_fun hUM r) i)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hm
    simp only [M₁, M₂, of_apply, mul_zero, Finset.sum_const_zero, add_zero, map_sum, map_mul,
      Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply] at hm
    have hlhs :
        (∑ k : κ₁, Ubar r (Sum.inl k) * ψ₁.ofLp (k, i)) =
          ∑ k : κ₁, (starRingEnd ℂ) (U r (Sum.inl k)) *
            (starRingEnd ℂ) ((starRingEnd ℂ) (ψ₁.ofLp (k, i))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Ubar]
    rw [hlhs]
    cases r with
    | inl k => simpa [map_zero] using hm
    | inr k => simpa [Complex.star_def] using hm
  have hstep (a : α) :
      W * (V₁ * (((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ K a) * Cslib.Quantum.pureState ψ₁ *
          ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ K a)ᴴ) * V₁ᴴ) * Wᴴ =
        V₂ * (((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ K a) * Cslib.Quantum.pureState ψ₂ *
          ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ K a)ᴴ) * V₂ᴴ := by
    rw [mul_pureState_conjTranspose, mul_pureState_conjTranspose, mul_pureState_conjTranspose,
      mul_pureState_conjTranspose, mul_pureState_conjTranspose]
    congr 1
    apply WithLp.ofLp_injective 2
    ext ⟨r, x⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    have hV₁_vec (v : κ₁ × ι' → ℂ) (b : κ₁ ⊕ κ₂) (y : ι') :
        (∑ k : κ₁, ∑ z : ι', V₁ (b, y) (k, z) * v (k, z)) =
          match b with
          | Sum.inl k => v (k, y)
          | Sum.inr _ => 0 := by
      cases b with
      | inl k₀ =>
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single y]
          · simp [V₁]
          · intro z _ hz; simp [V₁, hz.symm]
          · intro h; exact absurd (Finset.mem_univ y) h
        · intro k _ hk
          exact Finset.sum_eq_zero fun z _ ↦ by simp [V₁, hk.symm]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      | inr _ =>
        exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun z _ ↦ by simp [V₁]
    have hV₂_vec (v : κ₂ × ι' → ℂ) (b : κ₁ ⊕ κ₂) (y : ι') :
        (∑ k : κ₂, ∑ z : ι', V₂ (b, y) (k, z) * v (k, z)) =
          match b with
          | Sum.inl _ => 0
          | Sum.inr k => v (k, y) := by
      cases b with
      | inl _ =>
        exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun z _ ↦ by simp [V₂]
      | inr k₀ =>
        rw [Finset.sum_eq_single k₀]
        · rw [Finset.sum_eq_single y]
          · simp [V₂]
          · intro z _ hz; simp [V₂, hz.symm]
          · intro h; exact absurd (Finset.mem_univ y) h
        · intro k _ hk
          exact Finset.sum_eq_zero fun z _ ↦ by simp [V₂, hk.symm]
        · intro h; exact absurd (Finset.mem_univ k₀) h
    have hK₁ (k : κ₁) (y : ι') :
        (∑ k' : κ₁, ∑ i : ι, ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ K a) (k, y) (k', i) * ψ₁.ofLp (k', i)) =
          ∑ i : ι, K a y i * ψ₁.ofLp (k, i) := by
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [kroneckerMap_apply]
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun i _ ↦ by
          simp [kroneckerMap_apply, Matrix.one_apply_ne hk'.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hK₂ (k : κ₂) (y : ι') :
        (∑ k' : κ₂, ∑ i : ι, ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ K a) (k, y) (k', i) * ψ₂.ofLp (k', i)) =
          ∑ i : ι, K a y i * ψ₂.ofLp (k, i) := by
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [kroneckerMap_apply]
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun i _ ↦ by
          simp [kroneckerMap_apply, Matrix.one_apply_ne hk'.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hW_vec (f : κ₁ ⊕ κ₂ → ι' → ℂ) :
        (∑ b : κ₁ ⊕ κ₂, ∑ y : ι', W (r, x) (b, y) * f b y) =
          ∑ b : κ₁ ⊕ κ₂, Ubar r b * f b x := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · change (Ubar r b * (1 : Matrix ι' ι' ℂ) x x) * f b x = Ubar r b * f b x
        rw [Matrix.one_apply_eq, mul_one]
      · intro y _ hy
        change (Ubar r b * (1 : Matrix ι' ι' ℂ) x y) * f b y = 0
        rw [Matrix.one_apply_ne hy.symm, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hV₁_eq :
        (∑ b : κ₁ ⊕ κ₂, ∑ y : ι', W (r, x) (b, y) *
          ∑ k : κ₁, ∑ z : ι', V₁ (b, y) (k, z) *
            ∑ k' : κ₁, ∑ i : ι, ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ K a) (k, z) (k', i) * ψ₁.ofLp (k', i)) =
          ∑ b : κ₁ ⊕ κ₂, Ubar r b *
            match b with
            | Sum.inl k => ∑ i : ι, K a x i * ψ₁.ofLp (k, i)
            | Sum.inr _ => 0 := by
      rw [hW_vec]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      rw [hV₁_vec (fun p ↦ ∑ k' : κ₁, ∑ i : ι,
        ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ K a) p (k', i) * ψ₁.ofLp (k', i)) b x]
      cases b with
      | inl k => exact hK₁ k x
      | inr _ => rfl
    have hV₂_eq :
        (∑ k : κ₂, ∑ z : ι', V₂ (r, x) (k, z) *
          ∑ k' : κ₂, ∑ i : ι, ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ K a) (k, z) (k', i) * ψ₂.ofLp (k', i)) =
          match r with
          | Sum.inl _ => 0
          | Sum.inr k => ∑ i : ι, K a x i * ψ₂.ofLp (k, i) := by
      rw [hV₂_vec (fun p ↦ ∑ k' : κ₂, ∑ i : ι,
        ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ K a) p (k', i) * ψ₂.ofLp (k', i)) r x]
      cases r with
      | inl _ => rfl
      | inr k => exact hK₂ k x
    rw [hV₁_eq, hV₂_eq, Fintype.sum_sum_type]
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hlhs :
        (∑ i : ι, ∑ k : κ₁, Ubar r (Sum.inl k) * (K a x i * ψ₁.ofLp (k, i))) =
          ∑ i : ι, K a x i * ∑ k : κ₁, Ubar r (Sum.inl k) * ψ₁.ofLp (k, i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlhs]
    simp_rw [hUvec]
    cases r with
    | inl _ => simp
    | inr k => rfl
  have hconj : W * (V₁ * Ω₁ * V₁ᴴ) * Wᴴ = V₂ * Ω₂ * V₂ᴴ := by
    dsimp only [Ω₁, Ω₂]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ hstep a
  calc
    Cslib.Quantum.vonNeumannEntropy Ω₁
        = Cslib.Quantum.vonNeumannEntropy (V₁ * Ω₁ * V₁ᴴ) :=
          (Cslib.Quantum.vonNeumannEntropy_conj_isometry hV₁ hΩ₁_psd.isHermitian).symm
    _ = Cslib.Quantum.vonNeumannEntropy (W * (V₁ * Ω₁ * V₁ᴴ) * Wᴴ) :=
          (Cslib.Quantum.vonNeumannEntropy_conj_isometry hW
            (hΩ₁_psd.mul_mul_conjTranspose_same V₁).isHermitian).symm
    _ = Cslib.Quantum.vonNeumannEntropy (V₂ * Ω₂ * V₂ᴴ) := by rw [hconj]
    _ = Cslib.Quantum.vonNeumannEntropy Ω₂ :=
          Cslib.Quantum.vonNeumannEntropy_conj_isometry hV₂ hΩ₂_psd.isHermitian

/-- Purification invariance of `depolarizingCoherentInfo`: for any finite reference system `κ` and
any purification `Ψ` of `ρ` (`Tr_κ |Ψ⟩⟨Ψ| = ρ`), `I_c(ρ, 𝒟_p^{⊗ n})` equals
`S(𝒟_p^{⊗ n}(ρ)) - S((id_κ ⊗ 𝒟_p^{⊗ n})(|Ψ⟩⟨Ψ|))`. -/
theorem depolarizingCoherentInfo_eq_of_purification {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (Ψ : EuclideanSpace ℂ (κ × (Fin n → Fin 2)))
    (hΨ : Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Ψ) = ρ) :
    depolarizingCoherentInfo n p ρ =
      Cslib.Quantum.vonNeumannEntropy (depolarizingPower n p ρ) -
        Cslib.Quantum.vonNeumannEntropy
          (idTensorDepolarizingPower κ n p (Cslib.Quantum.pureState Ψ)) := by
  rw [depolarizingCoherentInfo, idTensorDepolarizingPower_eq_kraus hp0 hp1,
    idTensorDepolarizingPower_eq_kraus hp0 hp1]
  congr 1
  exact vonNeumannEntropy_kraus_purification_eq Finset.univ (depolarizingPowerKraus n p)
    (canonicalPurification ρ) Ψ
    ((partialTraceLeft_pureState_canonicalPurification hρ).trans hΨ.symm)

/-! ### Coherent information data processing inequality -/

private lemma supportLE_one_kronecker_partialTraceLeft {κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    {Ω : Matrix (κ × ι) (κ × ι) ℂ} (hΩ : Ω.PosSemidef) :
    Cslib.Quantum.SupportLE Ω ((1 : Matrix κ κ ℂ) ⊗ₖ Cslib.Quantum.partialTraceLeft Ω) := by
  intro v hv
  have hv_slice (r : κ) : Cslib.Quantum.partialTraceLeft Ω *ᵥ (fun i ↦ v (r, i)) = 0 := by
    ext i
    have h := congr_fun hv (r, i)
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      Pi.zero_apply] at h ⊢
    rw [Finset.sum_eq_single r] at h
    · simpa [Matrix.one_apply_eq] using h
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Matrix.one_apply_ne hr'.symm, zero_mul, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hker_slice (r : κ) : Ω *ᵥ (fun p : κ × ι ↦ if p.1 = r then v (r, p.2) else 0) = 0 := by
    apply hΩ.dotProduct_mulVec_zero_iff.mp
    have hdiag_le :
        (star (fun i ↦ v (r, i)) ⬝ᵥ
          (Ω.submatrix (fun i ↦ (r, i)) (fun i ↦ (r, i)) *ᵥ fun i ↦ v (r, i))).re = 0 := by
      have hsum_zero :
          ∑ s : κ, (star (fun i ↦ v (r, i)) ⬝ᵥ
            (Ω.submatrix (fun i ↦ (s, i)) (fun i ↦ (s, i)) *ᵥ fun i ↦ v (r, i))).re = 0 := by
        rw [← Complex.re_sum]
        have hsum_eq :
            ∑ s : κ, star (fun i ↦ v (r, i)) ⬝ᵥ
                (Ω.submatrix (fun i ↦ (s, i)) (fun i ↦ (s, i)) *ᵥ fun i ↦ v (r, i)) =
              star (fun i ↦ v (r, i)) ⬝ᵥ
                (Cslib.Quantum.partialTraceLeft Ω *ᵥ fun i ↦ v (r, i)) := by
          rw [Cslib.Quantum.partialTraceLeft_eq_sum_submatrix, sum_mulVec, dotProduct_sum]
        rw [hsum_eq, hv_slice r, dotProduct_zero, Complex.zero_re]
      have hnonneg (s : κ) :
          0 ≤ (star (fun i ↦ v (r, i)) ⬝ᵥ
            (Ω.submatrix (fun i ↦ (s, i)) (fun i ↦ (s, i)) *ᵥ fun i ↦ v (r, i))).re := by
        have hpsd := hΩ.submatrix (fun i ↦ (s, i))
        have hnn := hpsd.dotProduct_mulVec_nonneg (fun i ↦ v (r, i))
        exact (RCLike.nonneg_iff.mp hnn).1
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ hnonneg s)).mp hsum_zero r
        (Finset.mem_univ r)
    have hq_eq :
        star (fun p : κ × ι ↦ if p.1 = r then v (r, p.2) else 0) ⬝ᵥ
            (Ω *ᵥ fun p : κ × ι ↦ if p.1 = r then v (r, p.2) else 0) =
          star (fun i ↦ v (r, i)) ⬝ᵥ
            (Ω.submatrix (fun i ↦ (r, i)) (fun i ↦ (r, i)) *ᵥ fun i ↦ v (r, i)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, submatrix_apply]
      rw [Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs; exact Finset.sum_eq_zero fun j _ ↦ by simp [hs]
        · intro h; exact absurd (Finset.mem_univ r) h
      · intro s _ hs; exact Finset.sum_eq_zero fun i _ ↦ by simp [hs]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hq_eq]
    have hnn := (hΩ.submatrix (fun i ↦ (r, i))).dotProduct_mulVec_nonneg (fun i ↦ v (r, i))
    have him : (star (fun i ↦ v (r, i)) ⬝ᵥ
        (Ω.submatrix (fun i ↦ (r, i)) (fun i ↦ (r, i)) *ᵥ fun i ↦ v (r, i))).im = 0 :=
      (RCLike.nonneg_iff.mp hnn).2
    exact Complex.ext hdiag_le him
  have hv_decomp : v = ∑ r : κ, fun p : κ × ι ↦ if p.1 = r then v (r, p.2) else 0 := by
    ext ⟨r, i⟩
    simp
  rw [hv_decomp, mulVec_sum]
  exact Finset.sum_eq_zero fun r _ ↦ hker_slice r

private lemma cfc_one_kronecker {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    cfc f ((1 : Matrix κ κ ℂ) ⊗ₖ B) = (1 : Matrix κ κ ℂ) ⊗ₖ cfc f B := by
  let φ : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix (κ × ι) (κ × ι) ℂ :=
    { toFun := fun M ↦ (1 : Matrix κ κ ℂ) ⊗ₖ M
      map_one' := one_kronecker_one
      map_mul' := fun A C ↦ by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := kronecker_zero (1 : Matrix κ κ ℂ)
      map_add' := fun A C ↦ kronecker_add _ _ _
      commutes' := fun c ↦ by
        ext ⟨r, i⟩ ⟨s, j⟩
        by_cases hrs : r = s <;> by_cases hij : i = j <;>
          simp [Algebra.algebraMap_eq_smul_one, kroneckerMap_apply, hrs, hij]
      map_star' := fun A ↦ by
        change (1 : Matrix κ κ ℂ) ⊗ₖ Aᴴ = ((1 : Matrix κ κ ℂ) ⊗ₖ A)ᴴ
        rw [conjTranspose_kronecker, conjTranspose_one] }
  have hcont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  have hsa : IsSelfAdjoint ((1 : Matrix κ κ ℂ) ⊗ₖ B) := by
    change ((1 : Matrix κ κ ℂ) ⊗ₖ B)ᴴ = (1 : Matrix κ κ ℂ) ⊗ₖ B
    rw [conjTranspose_kronecker, conjTranspose_one, hB.eq]
  exact (StarAlgHomClass.map_cfc φ f B (B.finite_real_spectrum.continuousOn f) hcont
    hB.isSelfAdjoint hsa).symm

private lemma trace_mul_one_kronecker {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (Ω : Matrix (κ × ι) (κ × ι) ℂ) (M : Matrix ι ι ℂ) :
    (Ω * ((1 : Matrix κ κ ℂ) ⊗ₖ M)).trace = (Cslib.Quantum.partialTraceLeft Ω * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Cslib.Quantum.partialTraceLeft_apply, Finset.sum_mul]
  have hinner (r : κ) (i : ι) :
      (∑ s : κ, ∑ j : ι, Ω (r, i) (s, j) * ((1 : Matrix κ κ ℂ) ⊗ₖ M) (s, j) (r, i)) =
        ∑ j : ι, Ω (r, i) (r, j) * M j i := by
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [kroneckerMap_apply]
    · intro s _ hs
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [kroneckerMap_apply, Matrix.one_apply_ne hs]
    · intro h; exact absurd (Finset.mem_univ r) h
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

private lemma relativeEntropyReal_one_kronecker_partialTraceLeft {κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {Ω : Matrix (κ × ι) (κ × ι) ℂ} (hΩ : Ω.PosSemidef) :
    Cslib.Quantum.relativeEntropyReal Ω ((1 : Matrix κ κ ℂ) ⊗ₖ Cslib.Quantum.partialTraceLeft Ω) =
      Real.log 2 *
        (Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft Ω) -
          Cslib.Quantum.vonNeumannEntropy Ω) := by
  have hB : (Cslib.Quantum.partialTraceLeft Ω).IsHermitian :=
    (Cslib.Quantum.posSemidef_partialTraceLeft hΩ).isHermitian
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [Cslib.Quantum.relativeEntropyReal, cfc_one_kronecker Real.log hB, Matrix.mul_sub, trace_sub,
    trace_mul_one_kronecker, Complex.sub_re, Cslib.Quantum.vonNeumannEntropy,
    Cslib.Quantum.vonNeumannEntropy]
  field_simp [hlog2]
  ring

/-- **Data processing for coherent information**: post-processing the output system by any CPTP
Kraus channel `∑ a ∈ s, K_a (·) K_aᴴ` cannot increase `S(B) - S(RB)`. -/
theorem coherentInfo_kraus_le {κ ι ι' α : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (s : Finset α) (K : α → Matrix ι' ι ℂ) (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1)
    {Ω : Matrix (κ × ι) (κ × ι) ℂ} (hΩ : Ω.PosSemidef) :
    let Ω' := ∑ a ∈ s, ((1 : Matrix κ κ ℂ) ⊗ₖ K a) * Ω * ((1 : Matrix κ κ ℂ) ⊗ₖ K a)ᴴ
    Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft Ω') -
        Cslib.Quantum.vonNeumannEntropy Ω' ≤
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft Ω) -
        Cslib.Quantum.vonNeumannEntropy Ω := by
  intro Ω'
  have hK' : ∑ a ∈ s, ((1 : Matrix κ κ ℂ) ⊗ₖ K a)ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ K a) = 1 := by
    simp_rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [← one_kronecker_sum, hK, one_kronecker_one]
  have hσ_psd : ((1 : Matrix κ κ ℂ) ⊗ₖ Cslib.Quantum.partialTraceLeft Ω).PosSemidef :=
    PosSemidef.one.kronecker (Cslib.Quantum.posSemidef_partialTraceLeft hΩ)
  have hΩ'_psd : Ω'.PosSemidef :=
    posSemidef_finset_sum _ _ fun a _ ↦ hΩ.mul_mul_conjTranspose_same _
  have hpt :
      ∑ a ∈ s, ((1 : Matrix κ κ ℂ) ⊗ₖ K a) *
            ((1 : Matrix κ κ ℂ) ⊗ₖ Cslib.Quantum.partialTraceLeft Ω) *
            ((1 : Matrix κ κ ℂ) ⊗ₖ K a)ᴴ =
        (1 : Matrix κ κ ℂ) ⊗ₖ Cslib.Quantum.partialTraceLeft Ω' := by
    have hpt' : Cslib.Quantum.partialTraceLeft Ω' =
        ∑ a ∈ s, K a * Cslib.Quantum.partialTraceLeft Ω * (K a)ᴴ := by
      dsimp only [Ω']
      rw [Cslib.Quantum.partialTraceLeft_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ext i j
      rw [Cslib.Quantum.partialTraceLeft_apply]
      have hterm (r : κ) :
          (((1 : Matrix κ κ ℂ) ⊗ₖ K a) * Ω * ((1 : Matrix κ κ ℂ) ⊗ₖ K a)ᴴ) (r, i) (r, j) =
            (K a * Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (r, v)) * (K a)ᴴ) i j := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · rw [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply_eq,
              one_mul, conjTranspose_apply]
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, submatrix_apply]
          · intro s' _ hs'
            exact Finset.sum_eq_zero fun x _ ↦ by
              rw [kroneckerMap_apply, Matrix.one_apply_ne hs'.symm, zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_univ r) h
        · intro s' _ hs'
          exact Finset.sum_eq_zero fun y _ ↦ by
            rw [conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply_ne hs'.symm, zero_mul,
              star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      simp_rw [hterm]
      rw [Cslib.Quantum.partialTraceLeft_eq_sum_submatrix, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.sum_apply]
    rw [hpt', one_kronecker_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have hdpi := Cslib.Quantum.relativeEntropy_kraus_le s (fun a ↦ (1 : Matrix κ κ ℂ) ⊗ₖ K a) hK'
    hΩ hσ_psd
  rw [hpt, Cslib.Quantum.relativeEntropy_of_supportLE
      (supportLE_one_kronecker_partialTraceLeft hΩ'_psd),
    Cslib.Quantum.relativeEntropy_of_supportLE
      (supportLE_one_kronecker_partialTraceLeft hΩ)] at hdpi
  have hreal :
      Cslib.Quantum.relativeEntropyReal Ω'
          ((1 : Matrix κ κ ℂ) ⊗ₖ Cslib.Quantum.partialTraceLeft Ω') ≤
        Cslib.Quantum.relativeEntropyReal Ω
          ((1 : Matrix κ κ ℂ) ⊗ₖ Cslib.Quantum.partialTraceLeft Ω) :=
    WithTop.coe_le_coe.mp hdpi
  rw [relativeEntropyReal_one_kronecker_partialTraceLeft hΩ'_psd,
    relativeEntropyReal_one_kronecker_partialTraceLeft hΩ] at hreal
  exact le_of_mul_le_mul_left hreal (Real.log_pos (by norm_num))

/-- **Lemma 3 (`lem:monotone`, general `n`)**: For every fixed `n`-qubit input density matrix `ρ`,
the map `p ↦ I_c(ρ, 𝒟_p^{⊗ n})` is nonincreasing on `[0, 1/4]`. -/
theorem depolarizingCoherentInfo_antitone (n : ℕ)
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    AntitoneOn (fun p ↦ depolarizingCoherentInfo n p ρ) (Set.Icc 0 (1 / 4)) := by
  intro p₁ hp₁ p₂ hp₂ h12
  obtain ⟨q, hq, hfac⟩ := depolarizingChannel_factor_of_le h12 hp₂.2
  have hq3 : q ≤ 1 / 3 := hq.2.trans (by norm_num)
  have hp₁3 : p₁ ≤ 1 / 3 := hp₁.2.trans (by norm_num)
  have hcomp_val : p₁ + q - 4 * p₁ * q = p₂ := by
    have h0 := congr_fun (congr_fun (hfac (Matrix.single 0 1 1)) 0) 1
    rw [depolarizingChannel_comp, depolarizingChannel_eq_affine,
      depolarizingChannel_eq_affine] at h0
    have htr : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).trace = 0 := by
      simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
    simp only [htr, zero_smul, smul_zero, add_zero, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, and_self, ↓reduceIte, mul_one] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.ofReal_re] at hre
    linarith
  let Ω₁ := idTensorDepolarizingPower (Fin n → Fin 2) n p₁
    (Cslib.Quantum.pureState (canonicalPurification ρ))
  have hΩ₁_psd : Ω₁.PosSemidef :=
    posSemidef_idTensorDepolarizingPower hp₁.1 hp₁3 (Cslib.Quantum.posSemidef_pureState _)
  have hΩ₂_eq :
      idTensorDepolarizingPower (Fin n → Fin 2) n p₂
          (Cslib.Quantum.pureState (canonicalPurification ρ)) =
        ∑ a : Fin n → Fin 4,
          ((1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) ⊗ₖ depolarizingPowerKraus n q a) *
            Ω₁ *
          ((1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) ⊗ₖ depolarizingPowerKraus n q a)ᴴ := by
    rw [← idTensorDepolarizingPower_eq_kraus hq.1 hq3, idTensorDepolarizingPower_comp, hcomp_val]
  have hpt₁ : Cslib.Quantum.partialTraceLeft Ω₁ = depolarizingPower n p₁ ρ := by
    dsimp only [Ω₁]
    rw [partialTraceLeft_idTensorDepolarizingPower,
      partialTraceLeft_pureState_canonicalPurification hρ.posSemidef]
  have hpt₂ :
      Cslib.Quantum.partialTraceLeft
          (idTensorDepolarizingPower (Fin n → Fin 2) n p₂
            (Cslib.Quantum.pureState (canonicalPurification ρ))) =
        depolarizingPower n p₂ ρ := by
    rw [partialTraceLeft_idTensorDepolarizingPower,
      partialTraceLeft_pureState_canonicalPurification hρ.posSemidef]
  have hdpi := coherentInfo_kraus_le Finset.univ (depolarizingPowerKraus n q)
    (depolarizingPowerKraus_sum_eq_one hq.1 hq3) hΩ₁_psd
  dsimp only [depolarizingCoherentInfo]
  rw [← hpt₁, ← hpt₂, hΩ₂_eq]
  exact hdpi

/-- **Lemma 3 (`lem:monotone`, 45-qubit specialization)**: For every fixed 45-qubit input density
matrix `ρ`, `p ↦ I_c(ρ, 𝒟_p^{⊗ 45})` is nonincreasing on `[0, 1/4]`. -/
theorem depolarizingCoherentInfo_antitone_45
    (ρ : Matrix (Fin 45 → Fin 2) (Fin 45 → Fin 2) ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    AntitoneOn (fun p ↦ depolarizingCoherentInfo 45 p ρ) (Set.Icc 0 (1 / 4)) :=
  depolarizingCoherentInfo_antitone 45 ρ hρ

/-! ### Continuity of coherent information in `p` -/

private lemma cslib_vonNeumannEntropy_eq_tauceti_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    Cslib.Quantum.vonNeumannEntropy ρ = ρ.vonNeumannEntropy / Real.log 2 := by
  rw [Cslib.Quantum.vonNeumannEntropy_eq_sum_eigenvalues hρ,
    Matrix.IsHermitian.vonNeumannEntropy_eq_sum_negMulLog hρ]

/-- Continuity of the base-2 von Neumann entropy on Hermitian matrices. -/
lemma continuousOn_cslib_vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContinuousOn (Cslib.Quantum.vonNeumannEntropy : Matrix ι ι ℂ → ℝ) {A | A.IsHermitian} := by
  have hcont : ContinuousOn (fun A : Matrix ι ι ℂ ↦ A.vonNeumannEntropy / Real.log 2)
      {A | A.IsHermitian} :=
    Matrix.continuousOn_vonNeumannEntropy.div_const (Real.log 2)
  exact hcont.congr fun A hA ↦ cslib_vonNeumannEntropy_eq_tauceti_div hA

/-- Continuity of `p ↦ I_c(ρ, 𝒟_p^{⊗ n})` on `[0, 1/3]`. -/
theorem continuousOn_depolarizingCoherentInfo (n : ℕ)
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ContinuousOn (fun p ↦ depolarizingCoherentInfo n p ρ) (Set.Icc 0 (1 / 3)) := by
  unfold depolarizingCoherentInfo
  refine ContinuousOn.sub ?_ ?_
  · exact continuousOn_cslib_vonNeumannEntropy.comp
      (continuous_depolarizingPower n ρ).continuousOn
      fun p hp ↦ (posSemidef_depolarizingPower hp.1 hp.2 hρ.posSemidef).isHermitian
  · exact continuousOn_cslib_vonNeumannEntropy.comp
      (continuous_idTensorDepolarizingPower (κ := Fin n → Fin 2) n _).continuousOn
      fun p hp ↦
        (posSemidef_idTensorDepolarizingPower hp.1 hp.2
          (Cslib.Quantum.posSemidef_pureState _)).isHermitian

/-! ### Scope remark witness: non-monotonicity on `[1/4, 1/3]` -/

/-- The single-qubit maximally mixed density matrix `(1/2) I` indexed by `Fin 1 → Fin 2`. -/
noncomputable def singleQubitMaximallyMixed : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ)

/-- The single-qubit maximally mixed matrix is a density matrix. -/
lemma isDensityMatrix_singleQubitMaximallyMixed :
    Cslib.Quantum.IsDensityMatrix singleQubitMaximallyMixed := by
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hsmul : singleQubitMaximallyMixed =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) := by
      ext i j
      simp [singleQubitMaximallyMixed, Complex.real_smul]
    rw [hsmul]
    exact (PosSemidef.one (n := Fin 1 → Fin 2) (R := ℂ)).smul hpos
  · simp [singleQubitMaximallyMixed, trace_smul, trace_one]

/-- **Remark (`scope`)**: For the maximally mixed single-qubit input `I/2` and any `p ∈ [0, 1/3]`,
`I_c(I/2, 𝒟_p) = 1 - H(1 - 3p, p, p, p)` in bits. -/
theorem depolarizingCoherentInfo_maximallyMixed {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    depolarizingCoherentInfo 1 p singleQubitMaximallyMixed =
      1 - (Real.negMulLog (1 - 3 * p) + 3 * Real.negMulLog p) / Real.log 2 := by
  have hinv_sqrt2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      ((1 / 2 : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hout : depolarizingPower 1 p singleQubitMaximallyMixed = singleQubitMaximallyMixed := by
    rw [singleQubitMaximallyMixed, depolarizingPower_smul, depolarizingPower_one]
  have hS_out : Cslib.Quantum.vonNeumannEntropy (depolarizingPower 1 p singleQubitMaximallyMixed) =
      1 := by
    rw [hout]
    have hcard : ((Fintype.card (Fin 1 → Fin 2) : ℂ)⁻¹ •
        (1 : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ)) = singleQubitMaximallyMixed := by
      simp [singleQubitMaximallyMixed]
    rw [← hcard, Cslib.Quantum.vonNeumannEntropy_maximallyMixed]
    simp [Real.logb_self_eq_one]
  let e : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
  let Φ : EuclideanSpace ℂ ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) :=
    WithLp.toLp 2 fun q ↦ if q.1 = q.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
  have hΦ_pt : Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ) =
      singleQubitMaximallyMixed := by
    ext x y
    rw [Cslib.Quantum.partialTraceLeft_apply]
    simp only [Cslib.Quantum.pureState_apply, Φ, singleQubitMaximallyMixed]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
        exact hinv_sqrt2
      · simp [hxy]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [depolarizingCoherentInfo_eq_of_purification hp0 hp1
    isDensityMatrix_singleQubitMaximallyMixed.posSemidef Φ hΦ_pt, hS_out]
  let bellVec (a : Fin 4) : (Fin 1 → Fin 2) × (Fin 1 → Fin 2) → ℂ :=
    fun q ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * pauliMatrix a (q.2 0) (q.1 0)
  let U : Matrix ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) (Fin 4) ℂ :=
    Matrix.of fun q a ↦ bellVec a q
  have hU : Uᴴ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner :
        ∑ x : Fin 1 → Fin 2, ∑ y : Fin 1 → Fin 2, Uᴴ a (x, y) * U (x, y) b =
          ((1 / 2 : ℝ) : ℂ) * (pauliMatrix a * pauliMatrix b).trace := by
      simp only [conjTranspose_apply, U, of_apply, bellVec, map_mul, Complex.star_def, map_inv₀,
        Complex.conj_ofReal]
      have hreidx :
          ∑ x : Fin 1 → Fin 2, ∑ y : Fin 1 → Fin 2,
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (pauliMatrix a (y 0) (x 0))) *
                (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * pauliMatrix b (y 0) (x 0)) =
            ∑ i : Fin 2, ∑ j : Fin 2,
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (pauliMatrix a j i)) *
                (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * pauliMatrix b j i) := by
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp e.symm]
        rfl
      rw [hreidx]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hha := congr_fun (congr_fun (pauliMatrix_isHermitian a).eq i) j
      simp only [conjTranspose_apply, Complex.star_def] at hha
      rw [hha]
      calc
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * pauliMatrix a i j) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * pauliMatrix b j i)
            = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                (pauliMatrix a i j * pauliMatrix b j i) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * (pauliMatrix a i j * pauliMatrix b j i) := by rw [hinv_sqrt2]
    rw [hinner, trace_pauliMatrix_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Matrix.one_apply_eq]
      norm_num
    · simp [hab, Matrix.one_apply_ne]
  have hChoi :
      idTensorDepolarizingPower (Fin 1 → Fin 2) 1 p (Cslib.Quantum.pureState Φ) =
        U * diagonal (fun a : Fin 4 ↦ (pauliWeight p a : ℂ)) * Uᴴ := by
    ext ⟨r, x⟩ ⟨c, y⟩
    rw [idTensorDepolarizingPower_apply]
    have hrhs :
        (U * diagonal (fun a : Fin 4 ↦ (pauliWeight p a : ℂ)) * Uᴴ) (r, x) (c, y) =
          ∑ a : Fin 4, ((pauliWeight p a : ℝ) : ℂ) *
            (bellVec a (r, x) * star (bellVec a (c, y))) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [diagonal_apply_eq, conjTranspose_apply, U, of_apply]
        ring
      · intro b _ hb
        rw [diagonal_apply_ne _ hb, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hrhs, depolarizingPower_one_eq_sum_fin4, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.mul_apply]
    have hinner :
        (∑ z : Fin 1 → Fin 2,
            (pauliTensor (fun _ : Fin 1 ↦ a) *
              (Cslib.Quantum.pureState Φ).submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v))) x z *
            (pauliTensor (fun _ : Fin 1 ↦ a))ᴴ z y) =
          pauliMatrix a (x 0) (r 0) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (pauliMatrix a (y 0) (c 0)) := by
      rw [Finset.sum_eq_single c]
      · rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · rw [pauliTensor_apply, Fin.prod_univ_one, submatrix_apply,
            Cslib.Quantum.pureState_apply, conjTranspose_apply, pauliTensor_apply,
            Fin.prod_univ_one]
          dsimp only [Φ]
          simp only [↓reduceIte]
          have hha := congr_fun (congr_fun (pauliMatrix_isHermitian a).eq (c 0)) (y 0)
          simp only [conjTranspose_apply] at hha
          have hha' : star (pauliMatrix a (y 0) (c 0)) = pauliMatrix a (c 0) (y 0) := hha
          rw [hha']
          ring
        · intro w _ hw
          rw [submatrix_apply, Cslib.Quantum.pureState_apply]
          dsimp only [Φ]
          rw [ite_eq_right hw.symm, zero_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      · intro z _ hz
        rw [Matrix.mul_apply]
        have hzero : ∀ w : Fin 1 → Fin 2,
            pauliTensor (fun _ : Fin 1 ↦ a) x w *
              (Cslib.Quantum.pureState Φ).submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v)) w z = 0 := by
          intro w
          rw [submatrix_apply, Cslib.Quantum.pureState_apply]
          dsimp only [Φ]
          rw [ite_eq_right hz.symm, star_zero, mul_zero, mul_zero]
        rw [Finset.sum_eq_zero fun w _ ↦ hzero w, zero_mul]
      · intro h; exact absurd (Finset.mem_univ c) h
    rw [hinner]
    simp only [bellVec, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
    ring
  have hdiag_herm : (diagonal (fun a : Fin 4 ↦ (pauliWeight p a : ℂ))).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext a
    simp
  rw [hChoi, Cslib.Quantum.vonNeumannEntropy_conj_isometry hU hdiag_herm,
    Cslib.Quantum.vonNeumannEntropy_diagonal, Fin.sum_univ_four,
    pauliWeight_zero, pauliWeight_of_ne_zero p (by decide),
    pauliWeight_of_ne_zero p (by decide), pauliWeight_of_ne_zero p (by decide)]
  congr 1
  congr 1
  ring

/-- **Remark (`scope`, counterexample to monotonicity on `[1/4, 1/3]`)**: At `p = 1/4` the
maximally mixed single-qubit coherent information equals `-1`, while at `p = 1/3` it equals
`1 - log₂ 3 > -1`. -/
theorem depolarizingCoherentInfo_maximallyMixed_nonmonotone_beyond_quarter :
    depolarizingCoherentInfo 1 (1 / 4) singleQubitMaximallyMixed = -1 ∧
      depolarizingCoherentInfo 1 (1 / 3) singleQubitMaximallyMixed = 1 - Real.logb 2 3 ∧
      depolarizingCoherentInfo 1 (1 / 4) singleQubitMaximallyMixed <
        depolarizingCoherentInfo 1 (1 / 3) singleQubitMaximallyMixed := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h14 : depolarizingCoherentInfo 1 (1 / 4) singleQubitMaximallyMixed = -1 := by
    rw [depolarizingCoherentInfo_maximallyMixed (by norm_num) (by norm_num)]
    have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have h1 : (1 - 3 * (1 / 4 : ℝ)) = 1 / 4 := by norm_num
    rw [h1, Real.negMulLog, hlog14]
    field_simp [hlog2_pos.ne']
    ring
  have h13 : depolarizingCoherentInfo 1 (1 / 3) singleQubitMaximallyMixed = 1 - Real.logb 2 3 := by
    rw [depolarizingCoherentInfo_maximallyMixed (by norm_num) (by norm_num)]
    have h0 : (1 - 3 * (1 / 3 : ℝ)) = 0 := by norm_num
    rw [h0, Real.negMulLog_zero, zero_add, Real.negMulLog, one_div, Real.log_inv, Real.logb]
    field_simp [hlog2_pos.ne']
  refine ⟨h14, h13, ?_⟩
  rw [h14, h13]
  have hlt : Real.logb 2 3 < 2 := by
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    linarith
  linarith

/-! ### Regularized coherent information (LSD quantum capacity) -/

/-- The `n`-shot coherent information `Q^{(1)}(𝒟_p^{⊗ n}) = sup_ρ I_c(ρ, 𝒟_p^{⊗ n})` (in bits). -/
noncomputable def singleLetterCoherentInfo (p : ℝ) (n : ℕ) : ℝ :=
  sSup { x : ℝ | ∃ ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
    Cslib.Quantum.IsDensityMatrix ρ ∧ x = depolarizingCoherentInfo n p ρ }

/-- The quantum capacity `Q(𝒟_p)` given by the Lloyd–Shor–Devetak regularized coherent-information
formula `sup_{n ≥ 1} Q^{(1)}(𝒟_p^{⊗ n}) / n` (in bits per channel use). -/
noncomputable def quantumCapacity (p : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = singleLetterCoherentInfo p n / (n : ℝ) }

/-- Upper bound `I_c(ρ, 𝒟_p^{⊗ n}) ≤ n` for any `n`-qubit density matrix `ρ` and `p ∈ [0, 1/3]`. -/
lemma depolarizingCoherentInfo_le_n {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    depolarizingCoherentInfo n p ρ ≤ (n : ℝ) := by
  unfold depolarizingCoherentInfo
  have h1 : Cslib.Quantum.vonNeumannEntropy (depolarizingPower n p ρ) ≤ (n : ℝ) := by
    have hle := Cslib.Quantum.vonNeumannEntropy_le_logb_card
      (isDensityMatrix_depolarizingPower hp0 hp1 hρ)
    simpa [Fintype.card_fun, Fintype.card_fin, Real.logb_pow, Real.logb_self_eq_one] using hle
  have h2 : 0 ≤ Cslib.Quantum.vonNeumannEntropy
      (idTensorDepolarizingPower (Fin n → Fin 2) n p
        (Cslib.Quantum.pureState (canonicalPurification ρ))) :=
    Cslib.Quantum.vonNeumannEntropy_nonneg
      (isDensityMatrix_idTensorDepolarizingPower hp0 hp1
        (isDensityMatrix_pureState_canonicalPurification hρ))
  linarith

/-- The set of `n`-shot coherent information values is bounded above for `p ∈ [0, 1/3]`. -/
lemma bddAbove_coherentInfo_set {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    BddAbove { x : ℝ | ∃ ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      Cslib.Quantum.IsDensityMatrix ρ ∧ x = depolarizingCoherentInfo n p ρ } :=
  ⟨(n : ℝ), fun _ ⟨_, hρ, hx⟩ ↦ hx ▸ depolarizingCoherentInfo_le_n hp0 hp1 hρ⟩

/-- The set of `n`-shot coherent information values is nonempty. -/
lemma nonempty_coherentInfo_set (n : ℕ) (p : ℝ) :
    { x : ℝ | ∃ ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      Cslib.Quantum.IsDensityMatrix ρ ∧ x = depolarizingCoherentInfo n p ρ }.Nonempty := by
  let ψ0 : EuclideanSpace ℂ (Fin n → Fin 2) := EuclideanSpace.single (fun _ ↦ 0) 1
  have hψ0 : ‖ψ0‖ = 1 := by simp [ψ0]
  exact ⟨depolarizingCoherentInfo n p (Cslib.Quantum.pureState ψ0), Cslib.Quantum.pureState ψ0,
    Cslib.Quantum.isDensityMatrix_pureState hψ0, rfl⟩

/-- Upper bound `Q^{(1)}(𝒟_p^{⊗ n}) ≤ n` for `p ∈ [0, 1/3]`. -/
lemma singleLetterCoherentInfo_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    singleLetterCoherentInfo p n ≤ (n : ℝ) :=
  csSup_le (nonempty_coherentInfo_set n p) fun _ ⟨_, hρ, hx⟩ ↦
    hx ▸ depolarizingCoherentInfo_le_n hp0 hp1 hρ

/-- Any `n`-qubit density matrix gives a lower bound on `Q^{(1)}(𝒟_p^{⊗ n})`. -/
lemma depolarizingCoherentInfo_le_singleLetter {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    depolarizingCoherentInfo n p ρ ≤ singleLetterCoherentInfo p n :=
  le_csSup (bddAbove_coherentInfo_set hp0 hp1) ⟨ρ, hρ, rfl⟩

/-- The set of regularized coherent information rates is bounded above by `1` for `p ∈ [0, 1/3]`. -/
lemma bddAbove_quantumCapacity_set {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    BddAbove { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = singleLetterCoherentInfo p n / (n : ℝ) } := by
  refine ⟨1, fun _ ⟨n, hn, hr⟩ ↦ ?_⟩
  rw [hr, div_le_one (Nat.cast_pos.mpr hn)]
  exact singleLetterCoherentInfo_le hp0 hp1

/-- **LSD capacity lower bound**: for every `n ≥ 1`, every `p ∈ [0, 1/3]`, and every `n`-qubit
density matrix `ρ`, `I_c(ρ, 𝒟_p^{⊗ n}) / n ≤ Q(𝒟_p)`. -/
theorem depolarizingCoherentInfo_div_le_quantumCapacity {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    depolarizingCoherentInfo n p ρ / (n : ℝ) ≤ quantumCapacity p := by
  calc
    depolarizingCoherentInfo n p ρ / (n : ℝ)
        ≤ singleLetterCoherentInfo p n / (n : ℝ) :=
          div_le_div_of_nonneg_right (depolarizingCoherentInfo_le_singleLetter hp0 hp1 hρ)
            (Nat.cast_nonneg n)
    _ ≤ quantumCapacity p :=
          le_csSup (bddAbove_quantumCapacity_set hp0 hp1) ⟨n, hn, rfl⟩

end Papers.arxiv_2608_15870
