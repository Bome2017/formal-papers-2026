module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Dubey, "Quantum Entanglement Halves
   the Oblivious Update Bandwidth", arXiv:2605.19248, https://arxiv.org/abs/2605.19248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import Papers.arxiv_2605_19248.CodespaceAndBell
public import Papers.arxiv_2605_19248.StorageCode

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder


/-!
# Entanglement-Assisted Oblivious Update Protocols and Multipartite Channels

Formalization of Section 2.3 (Entanglement-Assisted Model, Definition 2) and Section 4
(`(n, k) = (3, 2)` illustrative protocol) of Dubey (`arXiv:2605.19248v2`), together with the
multipartite quantum channel infrastructure connecting local helper CPTP encodings both to:
1. bipartite `enc_i ⊗ id_R` superdense-coding decompositions at any helper `i` (used in the
   converse theorems of Sections 6 and 7), and
2. multi-qudit Weyl--Heisenberg `quditPauliChannel` syndrome shifts (used in the CSS achievability
   constructions of Sections 4, 5, and 7).

## Main declarations

- `Papers.arxiv_2605_19248.reindexChannel`, `Papers.arxiv_2605_19248.reindexObservable`,
  `Papers.arxiv_2605_19248.pushforwardObservable`: unitary equivalence transport and classical
  post-processing of `QuantumChannel` and `QuantumObservable`.
- `Papers.arxiv_2605_19248.piChannel`, `Papers.arxiv_2605_19248.piChannel_apply`,
  `Papers.arxiv_2605_19248.reindexChannel_piSplitAt_piChannel`: finite tensor product of local
  helper quantum channels and bipartite splitting `(Φ i ⊗ id) ((id ⊗ Φ_{≠ i}) ρ)`.
- `Papers.arxiv_2605_19248.singleQuditPauliChannel`, `Papers.arxiv_2605_19248.quditBlockEquiv`,
  `Papers.arxiv_2605_19248.piChannel_singleQuditPauliChannel`,
  `Papers.arxiv_2605_19248.reindexChannel_piChannel_quditPauliChannel`: bridge from per-helper
  Pauli channels to global `quditPauliChannel`.
- `Papers.arxiv_2605_19248.QuantumObliviousUpdateProtocol`,
  `Papers.arxiv_2605_19248.quantumUpdateBandwidth`: entanglement-assisted oblivious update
  protocol model and bandwidth accounting (Section 2.3, Definition 2).
- `Papers.arxiv_2605_19248.section4Generators`, `Papers.arxiv_2605_19248.section4BellProtocol`,
  `Papers.arxiv_2605_19248.correctAll_section4BellProtocol`: end-to-end Hilbert-space `(3, 2)`
  protocol of Section 4.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19248v2`), Section 2.3
(Entanglement-Assisted Model and Definition 2) and Section 4 (`(n, k) = (3, 2)` example).
-/

public section

namespace Papers.arxiv_2605_19248

noncomputable section

open Matrix QuantumInformation
open scoped ComplexOrder

/-! ### 1. Unitary reindexing and observable post-processing -/

section ReindexingAndPostProcessing

private def reindexKraus {A B : Type*} [DecidableEq B] (e : A ≃ B) : CStarMatrix B A ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun b a ↦ if e a = b then 1 else 0)

private lemma reindexKraus_isometry {A B : Type*} [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) :
    (reindexKraus e).conjTranspose * reindexKraus e = 1 := by
  ext a₁ a₂
  rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
  have hterm (b : B) :
      (reindexKraus e).conjTranspose a₁ b * reindexKraus e b a₂ =
        if e a₁ = b then (if e a₂ = b then 1 else 0) else 0 := by
    rw [CStarMatrix.conjTranspose_apply]
    change star (if e a₁ = b then (1 : ℂ) else 0) * (if e a₂ = b then 1 else 0) = _
    by_cases h1 : e a₁ = b <;> simp [h1]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  simp [e.injective.eq_iff, eq_comm]

/-- Unitary quantum channel induced by a bijection `e : A ≃ B` of finite basis index types. -/
def reindexChannel {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) : QuantumChannel A B :=
  QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ reindexKraus e)
    (by rw [Fintype.sum_unique]; exact reindexKraus_isometry e)

/-- Entrywise evaluation of `reindexChannel`. -/
@[simp, grind =]
theorem reindexChannel_apply {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (X : CStarMatrix A A ℂ) (b₁ b₂ : B) :
    reindexChannel e X b₁ b₂ = X (e.symm b₁) (e.symm b₂) := by
  rw [reindexChannel, QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_unique]
  rw [CStarMatrix.mul_apply]
  have hleft (a₂ : A) :
      (reindexKraus e * X) b₁ a₂ = X (e.symm b₁) a₂ := by
    rw [CStarMatrix.mul_apply]
    have ht (a₁ : A) : reindexKraus e b₁ a₁ * X a₁ a₂ =
        if a₁ = e.symm b₁ then X a₁ a₂ else 0 := by
      change (if e a₁ = b₁ then (1 : ℂ) else 0) * X a₁ a₂ = _
      by_cases h : a₁ = e.symm b₁
      · subst h; simp
      · have hne : e a₁ ≠ b₁ := fun he ↦ h (e.eq_symm_apply.mpr he)
        simp [h, hne]
    simp_rw [ht]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hleft, CStarMatrix.conjTranspose_apply]
  have hright (a₂ : A) :
      X (e.symm b₁) a₂ * star (reindexKraus e b₂ a₂) =
        if a₂ = e.symm b₂ then X (e.symm b₁) a₂ else 0 := by
    change X (e.symm b₁) a₂ * star (if e a₂ = b₂ then (1 : ℂ) else 0) = _
    by_cases h : a₂ = e.symm b₂
    · subst h; simp
    · have hne : e a₂ ≠ b₂ := fun he ↦ h (e.eq_symm_apply.mpr he)
      simp [h, hne]
  simp_rw [hright]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `reindexChannel e` is unital (`reindexChannel e 1 = 1`). -/
@[simp]
theorem reindexChannel_one {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) : reindexChannel e 1 = 1 := by
  ext b₁ b₂
  simp [CStarMatrix.one_apply, e.symm.injective.eq_iff]

/-- Transport of a `QuantumObservable` across a basis equivalence `e : A ≃ B`. -/
def reindexObservable {A B Ω : Type*} [Fintype A] [Fintype B] [Fintype Ω]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B)
    (E : QuantumObservable A Ω) : QuantumObservable B Ω :=
  QuantumObservable.mk (fun o ↦ reindexChannel e (E o))
    (fun o ↦ (reindexChannel e).map_nonneg (E.nonneg o))
    (by
      simp_rw [← QuantumChannel.toCP_apply, ← map_sum, E.sum_eq_one, QuantumChannel.toCP_apply,
        reindexChannel_one])

/-- Outcome probabilities are invariant under simultaneous `reindexObservable` and
`reindexChannel`. -/
theorem prob_reindexObservable_reindexChannel {A B Ω : Type*} [Fintype A] [Fintype B] [Fintype Ω]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B)
    (E : QuantumObservable A Ω) (ρ : CStarMatrix A A ℂ) (o : Ω) :
    (reindexObservable e E).prob (reindexChannel e ρ) o = E.prob ρ o := by
  rw [QuantumObservable.prob_apply, QuantumObservable.prob_apply, reindexObservable,
    QuantumObservable.mk_apply, CStarMatrix.trace_def, CStarMatrix.trace_def]
  simp only [Matrix.trace, Matrix.diag_apply, CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply,
    CStarMatrix.ofMatrix_symm_apply, reindexChannel_apply]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [← e.symm.sum_comp]

/-- Classical deterministic post-processing `f : Ω₁ → Ω₂` of a `QuantumObservable`. -/
def pushforwardObservable {A Ω₁ Ω₂ : Type*} [Fintype A] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq A] [DecidableEq Ω₂] (f : Ω₁ → Ω₂)
    (E : QuantumObservable A Ω₁) : QuantumObservable A Ω₂ :=
  QuantumObservable.mk
    (fun y ↦ ∑ o ∈ Finset.univ.filter (fun o ↦ f o = y), E o)
    (fun _ ↦ Finset.sum_nonneg fun o _ ↦ E.nonneg o)
    (by
      rw [Finset.sum_fiberwise]
      exact E.sum_eq_one)

/-- Evaluation of `pushforwardObservable` on outcome probabilities. -/
theorem prob_pushforwardObservable {A Ω₁ Ω₂ : Type*} [Fintype A] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq A] [DecidableEq Ω₂] (f : Ω₁ → Ω₂)
    (E : QuantumObservable A Ω₁) (ρ : CStarMatrix A A ℂ) (y : Ω₂) :
    (pushforwardObservable f E).prob ρ y =
      ∑ o ∈ Finset.univ.filter (fun o ↦ f o = y), E.prob ρ o := by
  simp only [QuantumObservable.prob_apply, pushforwardObservable, QuantumObservable.mk_apply,
    Finset.mul_sum, CStarMatrix.trace_sum]

/-- If `E` produces outcome `o` with probability `1` on density state `ρ`, then
`pushforwardObservable f E` produces `f o` with probability `1`. -/
theorem prob_pushforwardObservable_of_eq_one {A Ω₁ Ω₂ : Type*}
    [Fintype A] [Fintype Ω₁] [Fintype Ω₂] [DecidableEq A] [DecidableEq Ω₂]
    (f : Ω₁ → Ω₂) (E : QuantumObservable A Ω₁)
    {ρ : CStarMatrix A A ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {o : Ω₁} (ho : E.prob ρ o = 1) :
    (pushforwardObservable f E).prob ρ (f o) = 1 := by
  have hle1 : (pushforwardObservable f E).prob ρ (f o) ≤ 1 := by
    have hsum := (pushforwardObservable f E).sum_prob_eq_one hρ
    rw [← hsum]
    exact Finset.single_le_sum
      (fun y _ ↦ (pushforwardObservable f E).prob_nonneg hρ y) (Finset.mem_univ _)
  have hge1 : 1 ≤ (pushforwardObservable f E).prob ρ (f o) := by
    rw [prob_pushforwardObservable, ← ho]
    exact Finset.single_le_sum (fun o' _ ↦ E.prob_nonneg hρ o') (by simp)
  exact le_antisymm hle1 hge1

end ReindexingAndPostProcessing

/-! ### 2. Multipartite tensor product `piChannel` and bipartite / Pauli bridges -/

section MultipartiteChannel

private lemma conj_stdBasis_apply {A B : Type*} [Fintype A] [DecidableEq A]
    (K : CStarMatrix B A ℂ) (a b : A) (c d : B) :
    (K * CStarMatrix.stdBasis a b * K.conjTranspose) c d =
      K c a * star (K d b) := by
  have h1 : (K * CStarMatrix.stdBasis a b) c b = K c a := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single a]
    · simp [CStarMatrix.stdBasis_apply]
    · intro x _ hx; simp [CStarMatrix.stdBasis_apply, hx.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have h0 (y : A) (hy : y ≠ b) : (K * CStarMatrix.stdBasis a b) c y = 0 := by
    rw [CStarMatrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [CStarMatrix.stdBasis_apply, hy.symm]
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single b]
  · rw [h1, CStarMatrix.conjTranspose_apply]
  · intro y _ hy; rw [h0 y hy, zero_mul]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

private def chanKraus {A B : Type*} [Fintype A] [Fintype B]
    (Φ : QuantumChannel A B) : (A × B) → CStarMatrix B A ℂ :=
  Φ.toCP.exists_schrodingerKraus.choose

private lemma chanKraus_spec {A B : Type*} [Fintype A] [Fintype B]
    (Φ : QuantumChannel A B) (X : CStarMatrix A A ℂ) :
    Φ X = ∑ s, chanKraus Φ s * X * (chanKraus Φ s).conjTranspose :=
  Φ.toCP.exists_schrodingerKraus.choose_spec X

private lemma sum_chanKraus_conjTranspose_mul {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (Φ : QuantumChannel A B) :
    ∑ s, (chanKraus Φ s).conjTranspose * chanKraus Φ s = 1 := by
  ext a₁ a₂
  rw [← CStarMatrix.trace_stdBasis_mul a₂ a₁
    (∑ s, (chanKraus Φ s).conjTranspose * chanKraus Φ s)]
  rw [Finset.mul_sum, CStarMatrix.trace_sum]
  have hcyc (s : A × B) :
      CStarMatrix.trace (CStarMatrix.stdBasis a₂ a₁ *
          ((chanKraus Φ s).conjTranspose * chanKraus Φ s)) =
        CStarMatrix.trace (chanKraus Φ s * CStarMatrix.stdBasis a₂ a₁ *
          (chanKraus Φ s).conjTranspose) := by
    have hassoc₁ :
        CStarMatrix.stdBasis a₂ a₁ * ((chanKraus Φ s).conjTranspose * chanKraus Φ s) =
          (CStarMatrix.stdBasis a₂ a₁ * (chanKraus Φ s).conjTranspose) * chanKraus Φ s :=
      CStarMatrix.ofMatrix.symm.injective (Matrix.mul_assoc _ _ _).symm
    have hassoc₂ :
        chanKraus Φ s * (CStarMatrix.stdBasis a₂ a₁ * (chanKraus Φ s).conjTranspose) =
          chanKraus Φ s * CStarMatrix.stdBasis a₂ a₁ * (chanKraus Φ s).conjTranspose :=
      CStarMatrix.ofMatrix.symm.injective (Matrix.mul_assoc _ _ _).symm
    rw [hassoc₁, CStarMatrix.trace_mul_comm, hassoc₂]
  simp_rw [hcyc]
  rw [← CStarMatrix.trace_sum, ← chanKraus_spec Φ, Φ.trace_map]
  by_cases h : a₁ = a₂
  · subst h
    simp [CStarMatrix.trace_def, Matrix.trace, CStarMatrix.stdBasis_apply]
  · simp [CStarMatrix.trace_def, Matrix.trace, CStarMatrix.stdBasis_apply, h]

private def piKraus {ι : Type*} [Fintype ι] {H_in H_out : ι → Type*}
    [∀ i, Fintype (H_in i)] [∀ i, Fintype (H_out i)]
    (Φ : ∀ i, QuantumChannel (H_in i) (H_out i))
    (S : ∀ i, H_in i × H_out i) :
    CStarMatrix (∀ i, H_out i) (∀ i, H_in i) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun τ σ ↦ ∏ i, chanKraus (Φ i) (S i) (τ i) (σ i))

private lemma piKraus_apply {ι : Type*} [Fintype ι] {H_in H_out : ι → Type*}
    [∀ i, Fintype (H_in i)] [∀ i, Fintype (H_out i)]
    (Φ : ∀ i, QuantumChannel (H_in i) (H_out i))
    (S : ∀ i, H_in i × H_out i) (τ : ∀ i, H_out i) (σ : ∀ i, H_in i) :
    piKraus Φ S τ σ = ∏ i, chanKraus (Φ i) (S i) (τ i) (σ i) :=
  rfl

private lemma sum_piKraus_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_in H_out : ι → Type*} [∀ i, Fintype (H_in i)] [∀ i, Fintype (H_out i)]
    [∀ i, DecidableEq (H_in i)]
    (Φ : ∀ i, QuantumChannel (H_in i) (H_out i)) :
    ∑ S, (piKraus Φ S).conjTranspose * piKraus Φ S = 1 := by
  ext σ₁ σ₂
  rw [CStarMatrix.sum_apply, CStarMatrix.one_apply]
  simp_rw [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, piKraus_apply, star_prod,
    ← Finset.prod_mul_distrib]
  have hstep1 (S : ∀ i, H_in i × H_out i) :
      (∑ τ : ∀ i, H_out i,
          ∏ i, star (chanKraus (Φ i) (S i) (τ i) (σ₁ i)) *
            chanKraus (Φ i) (S i) (τ i) (σ₂ i)) =
        ∏ i, ∑ τ_i : H_out i,
          star (chanKraus (Φ i) (S i) τ_i (σ₁ i)) * chanKraus (Φ i) (S i) τ_i (σ₂ i) :=
    (Fintype.prod_sum (fun i (τ_i : H_out i) ↦
      star (chanKraus (Φ i) (S i) τ_i (σ₁ i)) * chanKraus (Φ i) (S i) τ_i (σ₂ i))).symm
  simp_rw [hstep1]
  rw [← Fintype.prod_sum (fun i (s : H_in i × H_out i) ↦ ∑ τ_i : H_out i,
    star (chanKraus (Φ i) s τ_i (σ₁ i)) * chanKraus (Φ i) s τ_i (σ₂ i))]
  have hfac (i : ι) :
      (∑ s : H_in i × H_out i, ∑ τ_i : H_out i,
          star (chanKraus (Φ i) s τ_i (σ₁ i)) * chanKraus (Φ i) s τ_i (σ₂ i)) =
        if σ₁ i = σ₂ i then 1 else 0 := by
    have hi := congrArg (fun M : CStarMatrix (H_in i) (H_in i) ℂ ↦ M (σ₁ i) (σ₂ i))
      (sum_chanKraus_conjTranspose_mul (Φ i))
    simpa only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      CStarMatrix.one_apply] using hi
  simp_rw [hfac]
  by_cases h : σ₁ = σ₂
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Multipartite tensor product `⨂ᵢ Φ i` of local quantum channels across a finite family `ι`. -/
def piChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_in H_out : ι → Type*} [∀ i, Fintype (H_in i)] [∀ i, Fintype (H_out i)]
    [∀ i, DecidableEq (H_in i)]
    (Φ : ∀ i, QuantumChannel (H_in i) (H_out i)) :
    QuantumChannel (∀ i, H_in i) (∀ i, H_out i) :=
  QuantumChannel.ofSchrodingerKraus (piKraus Φ) (sum_piKraus_conjTranspose_mul Φ)

/-- Canonical Kraus-independent entrywise formula for `piChannel Φ`. -/
theorem piChannel_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_in H_out : ι → Type*} [∀ i, Fintype (H_in i)] [∀ i, Fintype (H_out i)]
    [∀ i, DecidableEq (H_in i)]
    (Φ : ∀ i, QuantumChannel (H_in i) (H_out i))
    (X : CStarMatrix (∀ i, H_in i) (∀ i, H_in i) ℂ)
    (τ₁ τ₂ : ∀ i, H_out i) :
    piChannel Φ X τ₁ τ₂ =
      ∑ σ₁ : ∀ i, H_in i, ∑ σ₂ : ∀ i, H_in i,
        X σ₁ σ₂ * ∏ i, Φ i (CStarMatrix.stdBasis (σ₁ i) (σ₂ i)) (τ₁ i) (τ₂ i) := by
  rw [piChannel, QuantumChannel.ofSchrodingerKraus_apply, CStarMatrix.sum_apply]
  have hterm (S : ∀ i, H_in i × H_out i) :
      (piKraus Φ S * X * (piKraus Φ S).conjTranspose) τ₁ τ₂ =
        ∑ σ₁ : ∀ i, H_in i, ∑ σ₂ : ∀ i, H_in i,
          X σ₁ σ₂ * ∏ i, (chanKraus (Φ i) (S i) (τ₁ i) (σ₁ i) *
            star (chanKraus (Φ i) (S i) (τ₂ i) (σ₂ i))) := by
    rw [CStarMatrix.mul_apply]
    simp_rw [CStarMatrix.mul_apply, Finset.sum_mul, CStarMatrix.conjTranspose_apply,
      piKraus_apply, star_prod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    calc (∏ i, chanKraus (Φ i) (S i) (τ₁ i) (σ₁ i)) * X σ₁ σ₂ *
            ∏ i, star (chanKraus (Φ i) (S i) (τ₂ i) (σ₂ i))
        = X σ₁ σ₂ * ((∏ i, chanKraus (Φ i) (S i) (τ₁ i) (σ₁ i)) *
            ∏ i, star (chanKraus (Φ i) (S i) (τ₂ i) (σ₂ i))) := by ring
      _ = X σ₁ σ₂ * ∏ i, (chanKraus (Φ i) (S i) (τ₁ i) (σ₁ i) *
            star (chanKraus (Φ i) (S i) (τ₂ i) (σ₂ i))) := by
          rw [Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun i (s : H_in i × H_out i) ↦
    chanKraus (Φ i) s (τ₁ i) (σ₁ i) * star (chanKraus (Φ i) s (τ₂ i) (σ₂ i)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [chanKraus_spec (Φ i), CStarMatrix.sum_apply]
  exact (Finset.sum_congr rfl fun s _ ↦ conj_stdBasis_apply _ _ _ _ _).symm

/-- Action of `piChannel Φ` on a matrix unit `stdBasis σ₁ σ₂`. -/
@[simp]
theorem piChannel_stdBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_in H_out : ι → Type*} [∀ i, Fintype (H_in i)] [∀ i, Fintype (H_out i)]
    [∀ i, DecidableEq (H_in i)]
    (Φ : ∀ i, QuantumChannel (H_in i) (H_out i))
    (σ₁ σ₂ : ∀ i, H_in i) (τ₁ τ₂ : ∀ i, H_out i) :
    piChannel Φ (CStarMatrix.stdBasis σ₁ σ₂) τ₁ τ₂ =
      ∏ i, Φ i (CStarMatrix.stdBasis (σ₁ i) (σ₂ i)) (τ₁ i) (τ₂ i) := by
  rw [piChannel_apply, Finset.sum_eq_single σ₁]
  · rw [Finset.sum_eq_single σ₂]
    · simp
    · intro y _ hy; simp [CStarMatrix.stdBasis_apply, hy.symm]
    · intro h; exact (h (Finset.mem_univ σ₂)).elim
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [CStarMatrix.stdBasis_apply, hx.symm]
  · intro h; exact (h (Finset.mem_univ σ₁)).elim

/-- **Bipartite splitting of `piChannel` at helper `i`** (Steps 1–2 of `\label{thm:converse}` and
`\label{thm:general_converse}`): reindexing by `Equiv.piSplitAt i` factors `piChannel Φ ρ` as
`((Φ i).kronecker (.id R_out)) (((.id (H_in i)).kronecker (piChannel Φ_{≠ i})) ρ_split)`. -/
theorem reindexChannel_piSplitAt_piChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_in H_out : ι → Type*} [∀ j, Fintype (H_in j)] [∀ j, Fintype (H_out j)]
    [∀ j, DecidableEq (H_in j)] [∀ j, DecidableEq (H_out j)]
    (i : ι) (Φ : ∀ j, QuantumChannel (H_in j) (H_out j))
    (ρ : CStarMatrix (∀ j, H_in j) (∀ j, H_in j) ℂ) :
    reindexChannel (Equiv.piSplitAt i H_out) (piChannel Φ ρ) =
      ((Φ i).kronecker (QuantumChannel.id (∀ j : {j : ι // j ≠ i}, H_out j.1)))
        (((QuantumChannel.id (H_in i)).kronecker
            (piChannel fun j : {j : ι // j ≠ i} ↦ Φ j.1))
          (reindexChannel (Equiv.piSplitAt i H_in) ρ)) := by
  let Φ_rest : QuantumChannel (∀ j : {j : ι // j ≠ i}, H_in j.1)
      (∀ j : {j : ι // j ≠ i}, H_out j.1) :=
    piChannel fun j : {j : ι // j ≠ i} ↦ Φ j.1
  have hid1 : (Φ i).comp (QuantumChannel.id (H_in i)) = Φ i := by ext X; simp
  have hid2 : (QuantumChannel.id (∀ j : {j : ι // j ≠ i}, H_out j.1)).comp Φ_rest = Φ_rest := by
    ext X; simp
  have hcomp_id :
      ((Φ i).kronecker (QuantumChannel.id (∀ j : {j : ι // j ≠ i}, H_out j.1))).comp
        ((QuantumChannel.id (H_in i)).kronecker Φ_rest) =
      (Φ i).kronecker Φ_rest := by
    rw [← QuantumChannel.kronecker_comp, hid1, hid2]
  change reindexChannel (Equiv.piSplitAt i H_out) (piChannel Φ ρ) =
    (((Φ i).kronecker (QuantumChannel.id _)).comp
      ((QuantumChannel.id (H_in i)).kronecker Φ_rest))
      (reindexChannel (Equiv.piSplitAt i H_in) ρ)
  rw [hcomp_id]
  ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
  rw [reindexChannel_apply, piChannel_apply]
  symm
  change CompletelyPositiveMap.kroneckerLinearMap (Φ i).toCP Φ_rest.toCP
    (reindexChannel (Equiv.piSplitAt i H_in) ρ) (a₁, r₁) (a₂, r₂) = _
  rw [CompletelyPositiveMap.kroneckerLinearMap_apply]
  simp only [QuantumChannel.toCP_apply, reindexChannel_apply, Φ_rest, piChannel_stdBasis]
  symm
  let e_in := Equiv.piSplitAt i H_in
  set τ₁ := (Equiv.piSplitAt i H_out).symm (a₁, r₁)
  set τ₂ := (Equiv.piSplitAt i H_out).symm (a₂, r₂)
  have hτ₁_i : τ₁ i = a₁ := by simp [τ₁, Equiv.piSplitAt]
  have hτ₂_i : τ₂ i = a₂ := by simp [τ₂, Equiv.piSplitAt]
  have hτ₁_ne (j : {j : ι // j ≠ i}) : τ₁ j.1 = r₁ j := by simp [τ₁, Equiv.piSplitAt, j.2]
  have hτ₂_ne (j : {j : ι // j ≠ i}) : τ₂ j.1 = r₂ j := by simp [τ₂, Equiv.piSplitAt, j.2]
  calc (∑ σ₁ : ∀ j, H_in j, ∑ σ₂ : ∀ j, H_in j,
          ρ σ₁ σ₂ * ∏ j, Φ j (CStarMatrix.stdBasis (σ₁ j) (σ₂ j)) (τ₁ j) (τ₂ j))
      = ∑ p₁ : H_in i × (∀ j : {j : ι // j ≠ i}, H_in j.1),
          ∑ p₂ : H_in i × (∀ j : {j : ι // j ≠ i}, H_in j.1),
            ρ (e_in.symm p₁) (e_in.symm p₂) *
              ∏ j, Φ j (CStarMatrix.stdBasis (e_in.symm p₁ j) (e_in.symm p₂ j)) (τ₁ j) (τ₂ j) := by
        rw [← e_in.symm.sum_comp]
        refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        rw [← e_in.symm.sum_comp]
    _ = ∑ x₁ : H_in i, ∑ x₂ : (∀ j : {j : ι // j ≠ i}, H_in j.1),
          ∑ y₁ : H_in i, ∑ y₂ : (∀ j : {j : ι // j ≠ i}, H_in j.1),
            ρ (e_in.symm (x₁, x₂)) (e_in.symm (y₁, y₂)) *
              Φ i (CStarMatrix.stdBasis x₁ y₁) a₁ a₂ *
              ∏ j : {j : ι // j ≠ i}, Φ j.1 (CStarMatrix.stdBasis (x₂ j) (y₂ j)) (r₁ j) (r₂ j) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_assoc]
        congr 1
        have hx_i : e_in.symm (x₁, x₂) i = x₁ := by simp [e_in, Equiv.piSplitAt]
        have hy_i : e_in.symm (y₁, y₂) i = y₁ := by simp [e_in, Equiv.piSplitAt]
        rw [hx_i, hy_i, hτ₁_i, hτ₂_i]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hx_j : e_in.symm (x₁, x₂) j.1 = x₂ j := by simp [e_in, Equiv.piSplitAt, j.2]
        have hy_j : e_in.symm (y₁, y₂) j.1 = y₂ j := by simp [e_in, Equiv.piSplitAt, j.2]
        rw [hx_j, hy_j, hτ₁_ne j, hτ₂_ne j]
    _ = _ := by
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.sum_comm]

/-- Single-qudit Weyl--Heisenberg unitary channel `ρ ↦ W(x, z) ρ W(x, z)ᴴ` on `ZMod q`. -/
def singleQuditPauliChannel {q : ℕ} [NeZero q] (x z : ZMod q) :
    QuantumChannel (ZMod q) (ZMod q) :=
  QuantumChannel.ofSchrodingerKraus
    (fun _ : Unit ↦ CStarMatrix.ofMatrix (Matrix.weylHeisenberg x z)) <| by
      rw [Fintype.sum_unique]
      apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, ← CStarMatrix.star_eq_conjTranspose,
        CStarMatrix.ofMatrix_symm_star]
      change (Matrix.weylHeisenberg x z)ᴴ * Matrix.weylHeisenberg x z = 1
      rw [Matrix.weylHeisenberg_conjTranspose, smul_mul_assoc, Matrix.weylHeisenberg_mul,
        smul_smul, ← WeylHeisenberg.rootOfUnity_add]
      simp

/-- Evaluation of `singleQuditPauliChannel` on a matrix unit `stdBasis a b`. -/
theorem singleQuditPauliChannel_stdBasis {q : ℕ} [NeZero q] (x z a b c d : ZMod q) :
    singleQuditPauliChannel x z (CStarMatrix.stdBasis a b) c d =
      Matrix.weylHeisenberg x z c a * star (Matrix.weylHeisenberg x z d b) := by
  rw [singleQuditPauliChannel, QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_unique,
    conj_stdBasis_apply]
  rfl

/-- Tensor product of `k` single-qudit Pauli channels equals `quditPauliChannel` on
`Fin k → ZMod q`. -/
@[simp]
theorem piChannel_singleQuditPauliChannel {q k : ℕ} [NeZero q]
    (x z : Fin k → ZMod q)
    (ρ : CStarMatrix (Fin k → ZMod q) (Fin k → ZMod q) ℂ) :
    piChannel (fun i ↦ singleQuditPauliChannel (x i) (z i)) ρ =
      quditPauliChannel x z ρ := by
  ext τ₁ τ₂
  rw [piChannel_apply, quditPauliChannel_apply, CStarMatrix.mul_apply]
  simp_rw [CStarMatrix.mul_apply, Finset.sum_mul, CStarMatrix.conjTranspose_apply,
    singleQuditPauliChannel_stdBasis]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  have h1 : CStarMatrix.ofMatrix (quditPauliOp x z) τ₁ σ₁ =
      ∏ i, Matrix.weylHeisenberg (x i) (z i) (τ₁ i) (σ₁ i) :=
    quditPauliOp_apply x z τ₁ σ₁
  have h2 : CStarMatrix.ofMatrix (quditPauliOp x z) τ₂ σ₂ =
      ∏ i, Matrix.weylHeisenberg (x i) (z i) (τ₂ i) (σ₂ i) :=
    quditPauliOp_apply x z τ₂ σ₂
  rw [h1, h2, star_prod, Finset.prod_mul_distrib]
  ring

/-- Index bijection `Fin k × Fin β ≃ Fin (β * k)` sending helper `h` and local qudit `m` to
`h * β + m` (`I_h = {h β, …, (h + 1) β - 1}` in Step 2 of `\label{thm:general_achievability}`). -/
def quditBlockIdxEquiv (β k : ℕ) : Fin k × Fin β ≃ Fin (β * k) :=
  finProdFinEquiv.trans (finCongr (mul_comm k β))

/-- Value of `quditBlockIdxEquiv` on `(h, m)` is `h * β + m`. -/
@[simp, grind =]
theorem coe_quditBlockIdxEquiv {β k : ℕ} (h : Fin k) (m : Fin β) :
    (quditBlockIdxEquiv β k (h, m) : ℕ) = h.1 * β + m.1 := by
  simp only [quditBlockIdxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  change m.1 + β * h.1 = h.1 * β + m.1
  ring

/-- Flattening bijection `(Fin k → Fin β → α) ≃ (Fin (β * k) → α)` for `β`-qudit helper blocks. -/
def quditBlockEquiv (β k : ℕ) (α : Type*) : (Fin k → Fin β → α) ≃ (Fin (β * k) → α) :=
  (Equiv.curry (Fin k) (Fin β) α).symm.trans
    (Equiv.piCongrLeft' (fun _ ↦ α) (quditBlockIdxEquiv β k))

/-- Inverse evaluation of `quditBlockEquiv` extracts helper `h`'s `m`-th symbol `v (h * β + m)`. -/
@[simp, grind =]
theorem quditBlockEquiv_symm_apply {β k : ℕ} {α : Type*}
    (v : Fin (β * k) → α) (h : Fin k) (m : Fin β) :
    (quditBlockEquiv β k α).symm v h m = v (quditBlockIdxEquiv β k (h, m)) := by
  simp [quditBlockEquiv]

/-- Evaluation of `quditBlockEquiv` at `quditBlockIdxEquiv β k (h, m)`. -/
@[simp, grind =]
theorem quditBlockEquiv_apply_idx {β k : ℕ} {α : Type*}
    (u : Fin k → Fin β → α) (h : Fin k) (m : Fin β) :
    quditBlockEquiv β k α u (quditBlockIdxEquiv β k (h, m)) = u h m := by
  exact (quditBlockEquiv_symm_apply (quditBlockEquiv β k α u) h m).symm.trans
    (congrFun (congrFun ((quditBlockEquiv β k α).symm_apply_apply u) h) m)

/-- Reindexing `piChannel` of `k` local `β`-qudit Pauli channels via `quditBlockEquiv` produces
the global `quditPauliChannel` on `β * k` qudits. -/
theorem reindexChannel_piChannel_quditPauliChannel {q β k : ℕ} [NeZero q]
    (x z : Fin k → Fin β → ZMod q)
    (ρ : CStarMatrix (Fin k → Fin β → ZMod q) (Fin k → Fin β → ZMod q) ℂ) :
    reindexChannel (quditBlockEquiv β k (ZMod q))
        (piChannel (fun h ↦ quditPauliChannel (x h) (z h)) ρ) =
      quditPauliChannel (quditBlockEquiv β k (ZMod q) x) (quditBlockEquiv β k (ZMod q) z)
        (reindexChannel (quditBlockEquiv β k (ZMod q)) ρ) := by
  let e := quditBlockEquiv β k (ZMod q)
  have hstd {h : Fin k} (a b c d : Fin β → ZMod q) :
      quditPauliChannel (x h) (z h) (CStarMatrix.stdBasis a b) c d =
        quditPauliOp (x h) (z h) c a * star (quditPauliOp (x h) (z h) d b) := by
    rw [quditPauliChannel_apply, conj_stdBasis_apply]
    rfl
  have hprod (σ₁ σ₂ τ₁ τ₂ : Fin (β * k) → ZMod q) :
      (∏ h : Fin k, quditPauliOp (x h) (z h) (e.symm τ₁ h) (e.symm σ₁ h) *
          star (quditPauliOp (x h) (z h) (e.symm τ₂ h) (e.symm σ₂ h))) =
        quditPauliOp (e x) (e z) τ₁ σ₁ * star (quditPauliOp (e x) (e z) τ₂ σ₂) := by
    simp_rw [quditPauliOp_apply, star_prod, ← Finset.prod_mul_distrib, e,
      quditBlockEquiv_symm_apply]
    rw [← Fintype.prod_prod_type' (fun (h : Fin k) (m : Fin β) ↦
      Matrix.weylHeisenberg (x h m) (z h m) (τ₁ (quditBlockIdxEquiv β k (h, m)))
        (σ₁ (quditBlockIdxEquiv β k (h, m))) *
      star (Matrix.weylHeisenberg (x h m) (z h m) (τ₂ (quditBlockIdxEquiv β k (h, m)))
        (σ₂ (quditBlockIdxEquiv β k (h, m)))))]
    rw [← (quditBlockIdxEquiv β k).prod_comp]
    refine Finset.prod_congr rfl fun ⟨h, m⟩ _ ↦ ?_
    simp only [quditBlockEquiv_apply_idx]
  ext τ₁ τ₂
  rw [reindexChannel_apply, piChannel_apply, quditPauliChannel_apply, CStarMatrix.mul_apply]
  simp_rw [CStarMatrix.mul_apply, Finset.sum_mul, CStarMatrix.conjTranspose_apply,
    reindexChannel_apply, hstd]
  conv_rhs => rw [Finset.sum_comm]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  rw [hprod σ₁ σ₂ τ₁ τ₂]
  have h1 : CStarMatrix.ofMatrix (quditPauliOp (e x) (e z)) τ₁ σ₁ =
      quditPauliOp (e x) (e z) τ₁ σ₁ := rfl
  have h2 : CStarMatrix.ofMatrix (quditPauliOp (e x) (e z)) τ₂ σ₂ =
      quditPauliOp (e x) (e z) τ₂ σ₂ := rfl
  rw [h1, h2]
  ring

end MultipartiteChannel

/-! ### 3. Entanglement-assisted oblivious update protocols (Section 2.3) -/

section ProtocolModel

/-- Entanglement-assisted oblivious update protocol (Section 2.3, `main.tex` lines 145–155):
the `k` helpers share a pre-distributed density state `sharedState` on `∀ i, H_in i`, apply local
quantum channels `enc i (Γ (h i) *ᵥ m')` depending solely on their own updated classical storage,
and transmit `H_out i` to stale node `s`, which performs a joint quantum measurement
`meas (Γ s *ᵥ m)` on all received subsystems to determine `Γ s *ᵥ m'`. -/
structure QuantumObliviousUpdateProtocol.{u, v} {F : Type*} [Fintype F] [DecidableEq F]
    {n α k : ℕ} (Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F)
    (s : Fin n) (h : Fin k ↪ Fin n) where
  /-- Pre-shared quantum subsystem basis type held by helper `i`. -/
  H_in : Fin k → Type u
  /-- Transmitted quantum subsystem basis type sent by helper `i` to the stale node. -/
  H_out : Fin k → Type v
  /-- Finite basis instance on `H_in i`. -/
  instFintypeIn : ∀ i, Fintype (H_in i)
  /-- Decidable basis equality on `H_in i`. -/
  instDecEqIn : ∀ i, DecidableEq (H_in i)
  /-- Finite basis instance on `H_out i`. -/
  instFintypeOut : ∀ i, Fintype (H_out i)
  /-- Decidable basis equality on `H_out i`. -/
  instDecEqOut : ∀ i, DecidableEq (H_out i)
  /-- Pre-distributed joint density matrix shared by the `k` helpers prior to the update. -/
  sharedState : CStarMatrix (∀ i : Fin k, H_in i) (∀ i : Fin k, H_in i) ℂ
  /-- Validity of the pre-shared quantum state as a positive trace-one density matrix. -/
  isDensity_sharedState : CStarMatrix.IsDensityMatrix sharedState
  /-- Oblivious local CPTP encoding applied by helper `i` as a function of its share `d_i`. -/
  enc : ∀ i : Fin k, (Fin α → F) → QuantumChannel (H_in i) (H_out i)
  /-- Joint stale-node measurement (parametrized by stale side information `Γ s *ᵥ m`). -/
  meas : (Fin α → F) → QuantumObservable (∀ i : Fin k, H_out i) (Fin α → F)

attribute [instance] QuantumObliviousUpdateProtocol.instFintypeIn
attribute [instance] QuantumObliviousUpdateProtocol.instDecEqIn
attribute [instance] QuantumObliviousUpdateProtocol.instFintypeOut
attribute [instance] QuantumObliviousUpdateProtocol.instDecEqOut

/-- Joint quantum state received by stale node `s` when the updated file is `m'`. -/
def QuantumObliviousUpdateProtocol.receivedState.{u, v} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n α k : ℕ} {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (m' : Fin (α * k) → F) :
    CStarMatrix (∀ i : Fin k, P.H_out i) (∀ i : Fin k, P.H_out i) ℂ :=
  piChannel (fun i ↦ P.enc i (Γ (h i) *ᵥ m')) P.sharedState

/-- Zero-error correctness of `P` for bounded-weight (`≤ t`) file updates. -/
def QuantumObliviousUpdateProtocol.CorrectBounded.{u, v} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n α k : ℕ} {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) (t : ℕ) : Prop :=
  ∀ m m' : Fin (α * k) → F, IsBoundedUpdate t m m' →
    (P.meas (Γ s *ᵥ m)).prob (P.receivedState m') (Γ s *ᵥ m') = 1

/-- Zero-error correctness of `P` for single-symbol updates (Section 2.2 & 2.3). -/
def QuantumObliviousUpdateProtocol.CorrectSingleSymbol.{u, v} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n α k : ℕ} {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) : Prop :=
  ∀ m m' : Fin (α * k) → F, IsSingleSymbolUpdate m m' →
    (P.meas (Γ s *ᵥ m)).prob (P.receivedState m') (Γ s *ᵥ m') = 1

/-- Zero-error correctness of `P` for arbitrary multi-symbol updates (`\label{cor:multi}`). -/
def QuantumObliviousUpdateProtocol.CorrectAll.{u, v} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n α k : ℕ} {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F}
    {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) : Prop :=
  ∀ m m' : Fin (α * k) → F,
    (P.meas (Γ s *ᵥ m)).prob (P.receivedState m') (Γ s *ᵥ m') = 1

/-- `CorrectAll` implies `CorrectBounded t` for every `t`. -/
theorem QuantumObliviousUpdateProtocol.CorrectAll.correctBounded.{u, v}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    {P : QuantumObliviousUpdateProtocol.{u, v} Γ s h} (hall : P.CorrectAll) (t : ℕ) :
    P.CorrectBounded t :=
  fun m m' _ ↦ hall m m'

/-- `CorrectAll` implies `CorrectSingleSymbol`. -/
theorem QuantumObliviousUpdateProtocol.CorrectAll.correctSingleSymbol.{u, v}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    {P : QuantumObliviousUpdateProtocol.{u, v} Γ s h} (hall : P.CorrectAll) :
    P.CorrectSingleSymbol :=
  fun m m' _ ↦ hall m m'

/-- Total transmitted dimension bandwidth `∑ i, log₂ |H_out i|` in bits-equivalent
(`\label{thm:general_converse}`). -/
def QuantumObliviousUpdateProtocol.dimensionBandwidth.{u, v}
    {F : Type*} [Fintype F] [DecidableEq F] {n α k : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h) : ℝ :=
  ∑ i : Fin k, Real.logb 2 (Fintype.card (P.H_out i))

/-- Quantum update bandwidth `γ_u^q = k * β_q * log₂ q` in bits-equivalent
(Definition 2, `main.tex` lines 153–155). -/
def quantumUpdateBandwidth (k β_q q : ℕ) : ℝ :=
  (k : ℝ) * (β_q : ℝ) * Real.logb 2 q

/-- Definitional unfolding of `quantumUpdateBandwidth`. -/
theorem quantumUpdateBandwidth_def (k β_q q : ℕ) :
    quantumUpdateBandwidth k β_q q = (k : ℝ) * (β_q : ℝ) * Real.logb 2 q := by
  rfl

/-- When every helper transmits `β_q` qudits of dimension `q` (`|H_out i| = q ^ β_q`),
`P.dimensionBandwidth` equals `quantumUpdateBandwidth k β_q q`. -/
theorem dimensionBandwidth_eq_quantumUpdateBandwidth.{u, v}
    {F : Type*} [Fintype F] [DecidableEq F] {n α k β_q q : ℕ}
    {Γ : Fin n → Matrix (Fin α) (Fin (α * k)) F} {s : Fin n} {h : Fin k ↪ Fin n}
    (P : QuantumObliviousUpdateProtocol.{u, v} Γ s h)
    (hdim : ∀ i : Fin k, Fintype.card (P.H_out i) = q ^ β_q) :
    P.dimensionBandwidth = quantumUpdateBandwidth k β_q q := by
  unfold QuantumObliviousUpdateProtocol.dimensionBandwidth quantumUpdateBandwidth
  have hterm (i : Fin k) :
      Real.logb 2 (Fintype.card (P.H_out i)) = (β_q : ℝ) * Real.logb 2 q := by
    rw [hdim i, Nat.cast_pow, Real.logb_pow]
  simp_rw [hterm]
  simp [mul_assoc]

end ProtocolModel

/-! ### 4. End-to-end Hilbert-space `(3, 2)` protocol witness (Section 4) -/

section Section4Example

/-- Systematic `(n, k) = (3, 2)` MDS generator matrices `Γ₁, Γ₂, Γ₃` of Section 4 (`main.tex`
lines 178–184): `Γ₀ m = (m₀, m₁)`, `Γ₁ m = (m₂, m₃)`, `Γ₂ m = (m₀ + m₂, m₁ + m₃)`. -/
def section4Generators {F : Type*} [Field F] :
    Fin 3 → Matrix (Fin 2) (Fin (2 * 2)) F
  | 0 => !![1, 0, 0, 0; 0, 1, 0, 0]
  | 1 => !![0, 0, 1, 0; 0, 0, 0, 1]
  | 2 => !![1, 0, 1, 0; 0, 1, 0, 1]

/-- Evaluation of `section4Generators` on `m : Fin 4 → F` at all three storage nodes. -/
theorem section4Generators_mulVec {F : Type*} [Field F] (m : Fin (2 * 2) → F) :
    section4Generators 0 *ᵥ m = ![m 0, m 1] ∧
      section4Generators 1 *ᵥ m = ![m 2, m 3] ∧
      section4Generators 2 *ᵥ m = ![m 0 + m 2, m 1 + m 3] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext r; fin_cases r <;>
      simp [section4Generators, Matrix.mulVec, dotProduct, Fin.sum_univ_four])

/-- `section4Generators` is a genuine `(3, 2)` MDS storage code over any field `F`. -/
theorem isMDSGeneratorFamily_section4 {F : Type*} [Field F] :
    IsMDSGeneratorFamily (section4Generators (F := F)) := by
  rw [isMDSGeneratorFamily_iff]
  refine ⟨by decide, fun h ↦ ?_⟩
  have hfin : Module.finrank F (Fin (2 * 2) → F) = Module.finrank F (Fin 2 × Fin 2 → F) := by
    simp
  have hinj : Function.Injective (stackedGenerator (section4Generators (F := F)) h).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hm
    have hrow (u : Fin 2) : section4Generators (h u) *ᵥ m = 0 := by
      ext r
      simpa using congrFun hm (u, r)
    obtain ⟨h0, h1, h2⟩ := section4Generators_mulVec m
    have hex0 (hh : ∃ u, h u = 0) : m 0 = 0 ∧ m 1 = 0 := by
      rcases hh with ⟨u, hu⟩
      have hu0 := hrow u
      rw [hu, h0] at hu0
      exact ⟨by simpa using congrFun hu0 0, by simpa using congrFun hu0 1⟩
    have hex1 (hh : ∃ u, h u = 1) : m 2 = 0 ∧ m 3 = 0 := by
      rcases hh with ⟨u, hu⟩
      have hu1 := hrow u
      rw [hu, h1] at hu1
      exact ⟨by simpa using congrFun hu1 0, by simpa using congrFun hu1 1⟩
    have hex2 (hh : ∃ u, h u = 2) : m 0 + m 2 = 0 ∧ m 1 + m 3 = 0 := by
      rcases hh with ⟨u, hu⟩
      have hu2 := hrow u
      rw [hu, h2] at hu2
      exact ⟨by simpa using congrFun hu2 0, by simpa using congrFun hu2 1⟩
    have hcases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
      fin_cases x <;> simp
    have hne : h 0 ≠ h 1 := h.injective.ne (by decide)
    have hall : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by
      rcases hcases (h 0) with r0 | r0 | r0 <;> rcases hcases (h 1) with r1 | r1 | r1
      · exact (hne (r0.trans r1.symm)).elim
      · obtain ⟨a, b⟩ := hex0 ⟨0, r0⟩; obtain ⟨c, d⟩ := hex1 ⟨1, r1⟩; exact ⟨a, b, c, d⟩
      · obtain ⟨a, b⟩ := hex0 ⟨0, r0⟩; obtain ⟨c, d⟩ := hex2 ⟨1, r1⟩
        exact ⟨a, b, by simpa [a] using c, by simpa [b] using d⟩
      · obtain ⟨a, b⟩ := hex0 ⟨1, r1⟩; obtain ⟨c, d⟩ := hex1 ⟨0, r0⟩; exact ⟨a, b, c, d⟩
      · exact (hne (r0.trans r1.symm)).elim
      · obtain ⟨c, d⟩ := hex1 ⟨0, r0⟩; obtain ⟨a, b⟩ := hex2 ⟨1, r1⟩
        exact ⟨by simpa [c] using a, by simpa [d] using b, c, d⟩
      · obtain ⟨a, b⟩ := hex0 ⟨1, r1⟩; obtain ⟨c, d⟩ := hex2 ⟨0, r0⟩
        exact ⟨a, b, by simpa [a] using c, by simpa [b] using d⟩
      · obtain ⟨c, d⟩ := hex1 ⟨1, r1⟩; obtain ⟨a, b⟩ := hex2 ⟨0, r0⟩
        exact ⟨by simpa [c] using a, by simpa [d] using b, c, d⟩
      · exact (hne (r0.trans r1.symm)).elim
    rcases hall with ⟨hm0, hm1, hm2, hm3⟩
    ext j
    fin_cases j
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Helper embedding `(0, 1)` for Section 4 (nodes `0` and `1` assist stale node `2`). -/
def section4Helpers : Fin 2 ↪ Fin 3 :=
  ⟨![0, 1], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

/-- End-to-end Hilbert-space `(3, 2)` Bell CSS oblivious update protocol of Section 4
(`main.tex` lines 186–205). -/
def section4BellProtocol {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} (ha : a ≠ 0) :
    QuantumObliviousUpdateProtocol (section4Generators (F := ZMod q)) 2 section4Helpers where
  H_in _ := ZMod q
  H_out _ := ZMod q
  instFintypeIn _ := inferInstance
  instDecEqIn _ := inferInstance
  instFintypeOut _ := inferInstance
  instDecEqOut _ := inferInstance
  sharedState := bellState a
  isDensity_sharedState := isDensityMatrix_bellState a
  enc i d :=
    if i = 0 then singleQuditPauliChannel (d 0) (d 1)
    else singleQuditPauliChannel (-a * d 0) (a⁻¹ * d 1)
  meas _ :=
    pushforwardObservable (fun s ↦ ![s.1 0, s.2 0]) (cssObservable (isCSSParityPair_bell a ha))

/-- **Section 4 correctness (`main.tex` line 208)**: `section4BellProtocol` recovers
`Γ₃ m' = (m₁' + m₃', m₂' + m₄')` with probability `1` for every file `m, m' ∈ 𝔽_q^4`, with total
bandwidth `2 * log₂ q` bits-equivalent. -/
theorem correctAll_section4BellProtocol {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} (ha : a ≠ 0) :
    (section4BellProtocol ha).CorrectAll ∧
      (section4BellProtocol ha).CorrectSingleSymbol ∧
      (section4BellProtocol ha).dimensionBandwidth = quantumUpdateBandwidth 2 1 q := by
  have hall : (section4BellProtocol ha).CorrectAll := by
    intro m m'
    obtain ⟨h0, h1, h2⟩ := section4Generators_mulVec m'
    have h_enc0 : (section4BellProtocol ha).enc 0
        (section4Generators (section4Helpers 0) *ᵥ m') =
        singleQuditPauliChannel (m' 0) (m' 1) := by
      change singleQuditPauliChannel ((section4Generators 0 *ᵥ m') 0)
        ((section4Generators 0 *ᵥ m') 1) = _
      rw [h0]; rfl
    have h_enc1 : (section4BellProtocol ha).enc 1
        (section4Generators (section4Helpers 1) *ᵥ m') =
        singleQuditPauliChannel (-a * m' 2) (a⁻¹ * m' 3) := by
      change singleQuditPauliChannel (-a * (section4Generators 1 *ᵥ m') 0)
        (a⁻¹ * (section4Generators 1 *ᵥ m') 1) = _
      rw [h1]; rfl
    have henc : (fun i : Fin 2 ↦
        (section4BellProtocol ha).enc i (section4Generators (section4Helpers i) *ᵥ m')) =
        fun i ↦ singleQuditPauliChannel (![m' 0, -a * m' 2] i) (![m' 1, a⁻¹ * m' 3] i) := by
      funext i
      fin_cases i
      · exact h_enc0
      · exact h_enc1
    have hrec : (section4BellProtocol ha).receivedState m' =
        quditPauliChannel ![m' 0, -a * m' 2] ![m' 1, a⁻¹ * m' 3] (bellState a) := by
      unfold QuantumObliviousUpdateProtocol.receivedState
      rw [henc]
      exact piChannel_singleQuditPauliChannel _ _ (bellState a)
    have hdens : CStarMatrix.IsDensityMatrix ((section4BellProtocol ha).receivedState m') := by
      rw [hrec]
      exact (quditPauliChannel _ _).map_isDensityMatrix (isDensityMatrix_bellState a)
    have hprob := prob_quditPauliChannel_bellState ha (m' 0) (m' 1) (m' 2) (m' 3)
    rw [← hrec] at hprob
    have hpush := prob_pushforwardObservable_of_eq_one
      (fun s : (Fin 1 → ZMod q) × (Fin 1 → ZMod q) ↦ ![s.1 0, s.2 0])
      (cssObservable (isCSSParityPair_bell a ha)) hdens hprob
    change ((section4BellProtocol ha).meas (section4Generators 2 *ᵥ m)).prob
      ((section4BellProtocol ha).receivedState m') (section4Generators 2 *ᵥ m') = 1
    rw [h2]
    exact hpush
  refine ⟨hall, hall.correctSingleSymbol, ?_⟩
  exact dimensionBandwidth_eq_quantumUpdateBandwidth (section4BellProtocol ha)
    (fun _ ↦ by simp [section4BellProtocol, ZMod.card q])

end Section4Example

end

end Papers.arxiv_2605_19248
