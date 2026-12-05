module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_01555.PauliAlgebra
public import Papers.arxiv_2604_01555.HeisenbergSymmetries
public import Papers.arxiv_2604_01555.MatrixReductions
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Reduced Density Matrices, Partial-Trace Bridge, and U(1) Magnetization Blocks

Formalizes Section 5.1 of Wang–Jansen–Frerot–Renou–Magron–Acín (`arXiv:2604.01555v2`) under
standard Lean axioms:
1. `k`-body reduced density matrices (`rdmPosMatrix`, `rdmMatrix`) and partial-trace bridge to
   `TauCeti.QuantumSpin`.
2. Positivity and entrywise reality on states vanishing on odd-`y` strings.
3. `U(1)` magnetization sector block-diagonalization and `s_{yz}` spin-flip halving.
-/

public section

namespace Papers.arxiv_2604_01555

open Complex Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 3. Reduced Density Matrices, Partial-Trace Bridge, and U(1) Block-Diagonalization -/

section ReducedDensityAndU1

/-- Embedded subsystem `Λ_k = {castLE hk j | j : Fin k}` inside `Fin N`. -/
def subsiteFinset {k N : ℕ} (hk : k ≤ N) : Finset (Fin N) := Finset.univ.image (Fin.castLE hk)
theorem subsiteFinset_def {k N : ℕ} (hk : k ≤ N) :
    subsiteFinset hk = Finset.univ.image (Fin.castLE hk) := (rfl)
theorem mem_subsiteFinset_iff {k N : ℕ} (hk : k ≤ N) (i : Fin N) :
    i ∈ subsiteFinset hk ↔ i.1 < k := by
  simp only [subsiteFinset_def, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩

/-- Embeds a `k`-site Pauli string into `N` sites (`k ≤ N`) via `Fin.castLE hk`, padding sites
`≥ k` with identity (`none`). -/
def embedPauliString {k N : ℕ} (hk : k ≤ N) (q : PauliString k) : PauliString N :=
  fun i ↦ if hi : i ∈ subsiteFinset hk then q ⟨i.1, (mem_subsiteFinset_iff hk i).mp hi⟩ else none
theorem embedPauliString_def {k N : ℕ} (hk : k ≤ N) (q : PauliString k) : embedPauliString hk q =
    fun i ↦ if hi : i ∈ subsiteFinset hk then
      q ⟨i.1, (mem_subsiteFinset_iff hk i).mp hi⟩ else none := (rfl)
@[simp, grind =] theorem embedPauliString_apply_castLE {k N : ℕ} (hk : k ≤ N)
    (q : PauliString k) (j : Fin k) : embedPauliString hk q (Fin.castLE hk j) = q j := by
  simp [embedPauliString_def, (mem_subsiteFinset_iff hk (Fin.castLE hk j)).mpr j.2]
@[simp, grind =] theorem embedPauliString_apply_of_le {k N : ℕ} (hk : k ≤ N)
    (q : PauliString k) {i : Fin N} (hi : k ≤ i.1) : embedPauliString hk q i = none := by
  simp [embedPauliString_def, mem_subsiteFinset_iff, not_lt.mpr hi]

/-- Canonical `*`-algebra embedding `P_k →⋆ₐ[ℂ] P_N` sending `σ_j^a` to `σ_{castLE hk j}^a`. -/
noncomputable def embedPauliAlg {k N : ℕ} (hk : k ≤ N) : PauliAlgebra k →⋆ₐ[ℂ] PauliAlgebra N :=
  pauliAlgebraLift (fun j a ↦ sigma (Fin.castLE hk j) a)
    (fun j a ↦ isSelfAdjoint_sigma (Fin.castLE hk j) a) (fun j a ↦ sigma_sq (Fin.castLE hk j) a)
    (fun j ↦ sigma_x_mul_y (Fin.castLE hk j)) (fun j ↦ sigma_y_mul_z (Fin.castLE hk j))
    (fun j ↦ sigma_z_mul_x (Fin.castLE hk j))
    (fun j _ _ hab ↦ sigma_anticomm (i := Fin.castLE hk j) hab)
    (fun _ _ hj b c ↦ sigma_mul_comm_of_ne (fun h ↦ hj (Fin.castLE_injective hk h)) b c)
@[simp, grind =] theorem embedPauliAlg_sigma {k N : ℕ} (hk : k ≤ N) (j : Fin k) (a : PauliAxis) :
    embedPauliAlg hk (sigma j a) = sigma (Fin.castLE hk j) a :=
  pauliAlgebraLift_sigma _ _ _ _ _ _ _ _ j a
@[simp] theorem embedPauliAlg_sigmaOption {k N : ℕ} (hk : k ≤ N) (j : Fin k)
    (u : Option PauliAxis) :
    embedPauliAlg hk (sigmaOption j u) = sigmaOption (Fin.castLE hk j) u := by cases u <;> simp
theorem embedPauliAlg_pauliMonomial {k N : ℕ} (hk : k ≤ N) (q : PauliString k) :
    embedPauliAlg hk (pauliMonomial q) = pauliMonomial (embedPauliString hk q) := by
  rw [pauliMonomial_def, pauliMonomial_def, map_list_prod]
  have hsplit : List.finRange N = (List.finRange k).map (Fin.castLE hk) ++
      (List.finRange (N - k)).map
        (fun j : Fin (N - k) ↦ (⟨k + j.1, by have := j.2; omega⟩ : Fin N)) := by
    refine List.ext_getElem (by simp; omega) fun idx h1 h2 ↦ ?_
    simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange]
    split_ifs <;> simp; omega
  rw [hsplit, List.map_append, List.prod_append, List.map_map, show
      (List.finRange k).map (⇑(embedPauliAlg hk) ∘ fun i ↦ sigmaOption i (q i)) =
        (List.finRange k).map ((fun i ↦ sigmaOption i (embedPauliString hk q i)) ∘
          Fin.castLE hk) from List.map_congr_left fun j _ ↦ by simp,
    List.prod_eq_one (l := (List.map (fun i ↦ sigmaOption i (embedPauliString hk q i))
      ((List.finRange (N - k)).map (fun j : Fin (N - k) ↦
        (⟨k + j.1, by have := j.2; omega⟩ : Fin N))))) fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
      simp [show k ≤ (⟨k + j.1, by have := j.2; omega⟩ : Fin N).1 from Nat.le_add_right k j.1],
    mul_one, List.map_map]

/-- Unnormalized `k`-body reduced density matrix `ρ̃_{[k]}(ℓ)` (eq. `(5.2)`). -/
noncomputable def rdmPosMatrix {N : ℕ} (k : ℕ) (hk : k ≤ N) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    SpinMatrix k :=
  ∑ q : PauliString k, ℓ (pauliMonomial (embedPauliString hk q)) • pauliRep (pauliMonomial q)
theorem rdmPosMatrix_def {N : ℕ} (k : ℕ) (hk : k ≤ N) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    rdmPosMatrix k hk ℓ = ∑ q : PauliString k,
      ℓ (pauliMonomial (embedPauliString hk q)) • pauliRep (pauliMonomial q) := (rfl)

/-- Normalized `k`-body reduced density matrix `ρ_{[k]}(ℓ) = 2⁻ᵏ ρ̃_{[k]}(ℓ)` (eq. `(5.1)`). -/
noncomputable def rdmMatrix {N : ℕ} (k : ℕ) (hk : k ≤ N) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    SpinMatrix k := (2⁻¹ ^ k : ℂ) • rdmPosMatrix k hk ℓ
theorem rdmMatrix_def {N : ℕ} (k : ℕ) (hk : k ≤ N) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    rdmMatrix k hk ℓ = (2⁻¹ ^ k : ℂ) • rdmPosMatrix k hk ℓ := (rfl)
theorem rdmMatrix_eq_smul_rdmPosMatrix {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : rdmMatrix k hk ℓ = (2⁻¹ ^ k : ℂ) • rdmPosMatrix k hk ℓ := (rfl)

private def subsiteEquiv {k N : ℕ} (hk : k ≤ N) : Fin k ≃ ↥(subsiteFinset hk) where
  toFun j := ⟨Fin.castLE hk j, (mem_subsiteFinset_iff hk _).mpr j.2⟩
  invFun i := ⟨i.1.1, (mem_subsiteFinset_iff hk i.1).mp i.2⟩
  left_inv _ := rfl; right_inv _ := Subtype.ext (Fin.ext rfl)

/-- Equivalence between `k`-qubit configurations and configurations on `subsiteFinset hk`. -/
def subsiteConfigEquiv {k N : ℕ} (hk : k ≤ N) : SpinConfig k ≃ (↥(subsiteFinset hk) → Fin 2) where
  toFun σ i := σ ((subsiteEquiv hk).symm i); invFun τ j := τ (subsiteEquiv hk j)
  left_inv σ := funext fun j ↦ congrArg σ ((subsiteEquiv hk).left_inv j)
  right_inv τ := funext fun i ↦ congrArg τ ((subsiteEquiv hk).right_inv i)

/-- Equivalence between configurations on `Finset.univ : Finset (Fin N)` and `SpinConfig N`. -/
def univConfigEquiv (N : ℕ) : (↥(Finset.univ : Finset (Fin N)) → Fin 2) ≃ SpinConfig N where
  toFun f j := f ⟨j, Finset.mem_univ j⟩; invFun σ j := σ j.1
  left_inv _ := rfl; right_inv _ := rfl

private noncomputable def submatrixStarEquiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) : Matrix α α ℂ →⋆ₐ[ℂ] Matrix β β ℂ where
  toFun A := A.submatrix e.symm e.symm; map_one' := by simp
  map_mul' _ _ := by rw [Matrix.submatrix_mul_equiv]
  map_zero' := by simp
  map_add' _ _ := by ext; simp
  commutes' _ := by simp [Algebra.algebraMap_eq_smul_one, Matrix.submatrix_smul]
  map_star' _ := by simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]

private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix β β ℂ) : (A.submatrix e e).trace = A.trace := Equiv.sum_comp e fun r ↦ A r r

/-- Compatibility of `embedPauliAlg` with `TauCeti.QuantumSpin.inclusion`. -/
theorem pauliRep_embedPauliAlg {k N : ℕ} (hk : k ≤ N) (x : PauliAlgebra k) :
    pauliRep (embedPauliAlg hk x) =
      (TauCeti.QuantumSpin.inclusion (Finset.subset_univ (subsiteFinset hk))
        ((pauliRep x).submatrix (subsiteConfigEquiv hk).symm
          (subsiteConfigEquiv hk).symm)).submatrix
        (univConfigEquiv N).symm (univConfigEquiv N).symm := by
  let hsub := Finset.subset_univ (subsiteFinset hk)
  change (pauliRep.comp (embedPauliAlg hk)) x = ((submatrixStarEquiv (univConfigEquiv N)).comp
    ((TauCeti.QuantumSpin.inclusion hsub).comp
      ((submatrixStarEquiv (subsiteConfigEquiv hk)).comp pauliRep))) x
  congr 1; refine pauliAlgebra_hom_ext fun j a ↦ ?_; ext σ τ
  simp only [StarAlgHom.comp_apply, embedPauliAlg_sigma, pauliRep_sigma]
  change siteEmbed (Fin.castLE hk j) (pauliMatrix a) σ τ =
    (TauCeti.QuantumSpin.inclusion hsub ((siteEmbed j (pauliMatrix a)).submatrix
      (subsiteConfigEquiv hk).symm (subsiteConfigEquiv hk).symm))
      ((univConfigEquiv N).symm σ) ((univConfigEquiv N).symm τ)
  rw [siteEmbed_apply, TauCeti.QuantumSpin.inclusion_apply, Matrix.submatrix_apply,
    siteEmbed_apply]
  simp_rw [show ∀ (σ₀ : SpinConfig N) (l : Fin k), (subsiteConfigEquiv hk).symm
      (Finset.restrict₂ (π := fun _ ↦ Fin 2) hsub ((univConfigEquiv N).symm σ₀)) l =
      σ₀ (Fin.castLE hk l) from fun _ _ ↦ rfl]
  have hcond : (∀ j₁ : Fin N, ¬j₁ = Fin.castLE hk j → σ j₁ = τ j₁) ↔
      (∀ i : ↥(Finset.univ : Finset (Fin N)), (i : Fin N) ∉ subsiteFinset hk →
        (univConfigEquiv N).symm σ i = (univConfigEquiv N).symm τ i) ∧
        (∀ l : Fin k, ¬l = j → σ (Fin.castLE hk l) = τ (Fin.castLE hk l)) := by
    refine ⟨fun h ↦ ⟨fun i hi ↦ h i.1 fun heq ↦ hi (heq ▸ (mem_subsiteFinset_iff hk _).mpr j.2),
      fun l hlj ↦ h (Fin.castLE hk l) fun heq ↦ hlj (Fin.castLE_injective hk heq)⟩,
      fun ⟨h1, h2⟩ i hij ↦ if hi : i ∈ subsiteFinset hk then
        h2 ⟨i.1, (mem_subsiteFinset_iff hk i).mp hi⟩ fun heq ↦
          hij (Fin.ext (by simpa using congrArg Fin.val heq))
      else h1 ⟨i, Finset.mem_univ i⟩ hi⟩
  split_ifs with hL h1 h2 <;> try rfl
  · exact absurd (hcond.mp hL).2 h2
  · exact absurd (hcond.mp hL).1 h1
  · rename_i h1' h2'; exact absurd (hcond.mpr ⟨h1', h2'⟩) hL

/-- **Partial-Trace Bridge (eq. `(5.1)`):** when `ℓ f = tr(ρ π(f))`, `rdmMatrix k hk ℓ` agrees
with `TauCeti.QuantumSpin.partialTrace` of `ρ` onto the first `k` sites. -/
theorem rdmMatrix_eq_partialTrace_of_trace_mul {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (ρ : SpinMatrix N) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (hℓ : ∀ f : PauliAlgebra N, ℓ f = (ρ * pauliRep f).trace) :
    rdmMatrix k hk ℓ =
      (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (subsiteFinset hk))
        (ρ.submatrix (univConfigEquiv N) (univConfigEquiv N))).submatrix
        (subsiteConfigEquiv hk) (subsiteConfigEquiv hk) := by
  let hsub := Finset.subset_univ (subsiteFinset hk)
  let ρU := ρ.submatrix (univConfigEquiv N) (univConfigEquiv N)
  let σ := (TauCeti.QuantumSpin.partialTrace hsub ρU).submatrix
    (subsiteConfigEquiv hk) (subsiteConfigEquiv hk)
  have hcoeff (q : PauliString k) :
      ℓ (pauliMonomial (embedPauliString hk q)) = (σ * pauliRep (pauliMonomial q)).trace := by
    rw [hℓ, ← embedPauliAlg_pauliMonomial hk q, pauliRep_embedPauliAlg hk (pauliMonomial q),
      show ρ = ρU.submatrix (univConfigEquiv N).symm (univConfigEquiv N).symm from by simp [ρU],
      Matrix.submatrix_mul_equiv, trace_submatrix_equiv, ← TauCeti.QuantumSpin.trace_partialTrace
        hsub, TauCeti.QuantumSpin.partialTrace_mul_inclusion hsub,
      show TauCeti.QuantumSpin.partialTrace hsub ρU =
        σ.submatrix (subsiteConfigEquiv hk).symm (subsiteConfigEquiv hk).symm from by simp [σ],
      Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
  symm; let x := (pauliRepEquiv k).symm σ; have hx : pauliRep x = σ := pauliRep_pauliRepEquiv_symm σ
  change σ = rdmMatrix k hk ℓ
  conv_lhs => rw [← hx, eq_sum_pauliCoeff x, map_sum]
  simp only [map_smul, pauliCoeff_eq_trace_mul, hx, Matrix.trace_mul_comm (pauliRep _) σ]
  simp_rw [← hcoeff, ← smul_smul, ← Finset.smul_sum]; rfl

/-- **Normalized Partial-Trace Bridge (`expectation`):** expresses `rdmMatrix k hk ℓ` via
`TauCeti.QuantumSpin.expectation` onto `subsiteFinset hk`. -/
theorem rdmMatrix_eq_expectation_of_trace_mul {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (ρ : SpinMatrix N) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (hℓ : ∀ f : PauliAlgebra N, ℓ f = (ρ * pauliRep f).trace) :
    rdmMatrix k hk ℓ = (2 ^ (N - k) : ℂ) •
      (TauCeti.QuantumSpin.expectation (Finset.subset_univ (subsiteFinset hk))
        (ρ.submatrix (univConfigEquiv N) (univConfigEquiv N))).submatrix
        (subsiteConfigEquiv hk) (subsiteConfigEquiv hk) := by
  let hsub := Finset.subset_univ (subsiteFinset hk)
  let eComp : {i : ↥(Finset.univ : Finset (Fin N)) // (i : Fin N) ∉ subsiteFinset hk} ≃
      Fin (N - k) :=
    ⟨fun i ↦ ⟨i.1.1.1 - k, by
        have := Nat.not_lt.mp ((mem_subsiteFinset_iff hk i.1.1).not.mp i.2)
        have := i.1.1.2; omega⟩,
     fun j ↦ ⟨⟨⟨k + j.1, by have := j.2; omega⟩, Finset.mem_univ _⟩,
       by rw [mem_subsiteFinset_iff]; exact Nat.not_lt.mpr (Nat.le_add_right k j.1)⟩,
     fun ⟨⟨i, _⟩, hi⟩ ↦ Subtype.ext <| Subtype.ext <| Fin.ext <|
       Nat.add_sub_cancel' (Nat.not_lt.mp ((mem_subsiteFinset_iff hk i).not.mp hi)),
     fun j ↦ Fin.ext (Nat.add_sub_cancel_left k j.1)⟩
  have hexp : TauCeti.QuantumSpin.partialTrace hsub
      (ρ.submatrix (univConfigEquiv N) (univConfigEquiv N)) = (2 ^ (N - k) : ℂ) •
      TauCeti.QuantumSpin.expectation hsub
        (ρ.submatrix (univConfigEquiv N) (univConfigEquiv N)) := by
    rw [TauCeti.QuantumSpin.expectation_apply, show (Fintype.card ({i : ↥(Finset.univ :
          Finset (Fin N)) // (i : Fin N) ∉ subsiteFinset hk} → Fin 2) : ℂ) = (2 ^ (N - k) : ℂ) by
        rw [Fintype.card_fun, Fintype.card_congr eComp, Fintype.card_fin, Fintype.card_fin]
        norm_cast, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_smul]
  rw [rdmMatrix_eq_partialTrace_of_trace_mul k hk ρ ℓ hℓ, hexp]; rfl

/-- **Positivity of `rdmPosMatrix` (`(5.2)`):** for every `StarAlgebra.IsState ℓ`, the
unnormalized `k`-body reduced density matrix `rdmPosMatrix k hk ℓ` is positive semidefinite. -/
theorem posSemidef_rdmPosMatrix_of_isState {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ) :
    (rdmPosMatrix k hk ℓ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, rdmPosMatrix_def, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose, ← hℓ.map_star,
      ← map_star pauliRep (pauliMonomial q), star_pauliMonomial, star_pauliMonomial]
  · let σ₀ : SpinConfig k := fun _ ↦ 0
    let B : SpinMatrix k := Matrix.of fun σ τ ↦ if σ = σ₀ then star (x τ) else 0
    have hB_gram (τ σ : SpinConfig k) : (Bᴴ * B) τ σ = x τ * star (x σ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply]
      rw [Finset.sum_eq_single σ₀ (fun _ _ hu ↦ by simp [hu])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have htr_eq (M : SpinMatrix k) : (M * (Bᴴ * B)).trace = star x ⬝ᵥ (M *ᵥ x) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hB_gram, dotProduct, mulVec,
        Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    let f : PauliAlgebra k := (pauliRepEquiv k).symm B
    have hrep_sq : pauliRep (star f * f) = Bᴴ * B := by
      rw [map_mul, map_star, pauliRep_pauliRepEquiv_symm, Matrix.star_eq_conjTranspose]
    have hpos := hℓ.square_nonneg (embedPauliAlg hk f)
    rw [show ℓ (star (embedPauliAlg hk f) * embedPauliAlg hk f) =
        (2⁻¹ ^ k : ℂ) * (star x ⬝ᵥ (rdmPosMatrix k hk ℓ *ᵥ x)) by
      rw [← map_star, ← map_mul]; conv_lhs => rw [eq_sum_pauliCoeff (star f * f), map_sum]
      simp_rw [map_smul, map_sum, LinearMap.map_smul, smul_eq_mul, pauliCoeff_eq_trace_mul,
        hrep_sq, embedPauliAlg_pauliMonomial]
      rw [show (∑ q : PauliString k, ((2⁻¹ ^ k : ℂ) * (pauliRep (pauliMonomial q) *
            (Bᴴ * B)).trace) * ℓ (pauliMonomial (embedPauliString hk q))) =
          (2⁻¹ ^ k : ℂ) * (rdmPosMatrix k hk ℓ * (Bᴴ * B)).trace by
        rw [rdmPosMatrix_def, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring, htr_eq]] at hpos
    have hmul := mul_nonneg ((show ((2 ^ k : ℝ) : ℂ) = (2 ^ k : ℂ) by norm_cast) ▸
      Complex.zero_le_real.mpr (by positivity)) hpos
    rwa [← mul_assoc, (by rw [← mul_pow]; norm_num : (2 ^ k : ℂ) * (2⁻¹ ^ k : ℂ) = 1),
      one_mul] at hmul

/-- **Positivity of `rdmMatrix` (`(5.1)`):** for every `StarAlgebra.IsState ℓ`, `rdmMatrix k hk ℓ`
is positive semidefinite. -/
theorem posSemidef_rdmMatrix_of_isState {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ) :
    (rdmMatrix k hk ℓ).PosSemidef :=
  (posSemidef_rdmPosMatrix_of_isState k hk hℓ).smul
    ((show ((2⁻¹ ^ k : ℝ) : ℂ) = (2⁻¹ ^ k : ℂ) by push_cast; rfl) ▸
      Complex.zero_le_real.mpr (by positivity))

/-- Number of `y`-axis sites in a Pauli string `q : PauliString k`. -/
def pauliYCount {k : ℕ} (q : PauliString k) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ q i = some .y).card
theorem pauliYCount_def {k : ℕ} (q : PauliString k) :
    pauliYCount q = (Finset.univ.filter fun i : Fin k ↦ q i = some .y).card := (rfl)

private lemma prod_im_eq_zero_of_even {ι : Type*} [DecidableEq ι] (s u : Finset ι)
    (hs : s ⊆ u) (heven : Even s.card) (f : ι → ℂ) (hf_in : ∀ i ∈ s, (f i).re = 0)
    (hf_out : ∀ i ∈ u \ s, (f i).im = 0) : (∏ i ∈ u, f i).im = 0 := by
  rcases heven with ⟨m, hm⟩
  rw [← Finset.prod_sdiff hs, mul_comm, show (∏ i ∈ s, f i) =
      Complex.I ^ s.card * ((∏ i ∈ s, (f i).im : ℝ) : ℂ) from by
      rw [Finset.prod_congr rfl fun i hi ↦ show f i = Complex.I * ((f i).im : ℂ) from
        Complex.ext (by simp [hf_in i hi]) (by simp), Finset.prod_mul_distrib,
        Finset.prod_const, Complex.ofReal_prod],
    show (∏ i ∈ u \ s, f i) = ((∏ i ∈ u \ s, (f i).re : ℝ) : ℂ) from by
      rw [Finset.prod_congr rfl fun i hi ↦ show f i = ((f i).re : ℂ) from
        Complex.ext (by simp) (by simp [hf_out i hi]), Complex.ofReal_prod],
    show Complex.I ^ s.card = (((-1 : ℝ) ^ m : ℝ) : ℂ) from by
      rw [hm, ← two_mul, pow_mul, Complex.I_sq]; norm_cast,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- **Entrywise reality of `rdmPosMatrix`:** if `ℓ` vanishes on odd-`y` strings and is real on
`W̃_k`, then every entry of `rdmPosMatrix k hk ℓ` has zero imaginary part. -/
theorem rdmPosMatrix_im_eq_zero {N : ℕ} (k : ℕ) (hk : k ≤ N) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (hodd : ∀ q : PauliString k, Odd (pauliYCount q) →
      ℓ (pauliMonomial (embedPauliString hk q)) = 0)
    (hreal : ∀ q : PauliString k, (ℓ (pauliMonomial (embedPauliString hk q))).im = 0)
    (σ τ : SpinConfig k) : (rdmPosMatrix k hk ℓ σ τ).im = 0 := by
  rw [rdmPosMatrix_def, Matrix.sum_apply, Complex.im_sum]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_im]
  rcases Nat.even_or_odd (pauliYCount q) with heven | hodd_q
  · have hq_im : (pauliRep (pauliMonomial q) σ τ).im = 0 := by
      rw [pauliRep_pauliMonomial, tensorDiagMatrix_apply]
      refine prod_im_eq_zero_of_even _ Finset.univ (Finset.subset_univ _) heven _
        (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · rw [(Finset.mem_filter.mp hi).2, pauliOptionMatrix_some, pauliMatrix_y]
        generalize ha : σ i = a; generalize hb : τ i = b; fin_cases a <;> fin_cases b <;> simp
      · have hqi : q i ≠ some .y := fun h ↦ (Finset.mem_sdiff.mp hi).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        generalize ha : σ i = a; generalize hb : τ i = b; rcases h : q i with _ | c
        · rw [pauliOptionMatrix_none]; fin_cases a <;> fin_cases b <;> simp
        · cases c
          · rw [pauliOptionMatrix_some, pauliMatrix_x]; fin_cases a <;> fin_cases b <;> simp
          · exact absurd h hqi
          · rw [pauliOptionMatrix_some, pauliMatrix_z]; fin_cases a <;> fin_cases b <;> simp
    rw [hq_im, hreal q, mul_zero, zero_mul, add_zero]
  · rw [hodd q hodd_q]; simp

/-- Corollary: for a `StarAlgebra.IsState ℓ` vanishing on odd-`y` strings, `rdmPosMatrix k hk ℓ`
is entrywise real. -/
theorem rdmPosMatrix_im_eq_zero_of_isState {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ)
    (hodd : ∀ q : PauliString k, Odd (pauliYCount q) →
      ℓ (pauliMonomial (embedPauliString hk q)) = 0)
    (σ τ : SpinConfig k) : (rdmPosMatrix k hk ℓ σ τ).im = 0 :=
  rdmPosMatrix_im_eq_zero k hk ℓ hodd (fun q ↦ by
    have hconj := hℓ.map_star (pauliMonomial (embedPauliString hk q))
    rw [star_pauliMonomial, Complex.star_def] at hconj
    exact Complex.conj_eq_iff_im.mp hconj.symm) σ τ

/-- For a `StarAlgebra.IsState ℓ` vanishing on odd-`y` strings, the real matrix
`(rdmPosMatrix k hk ℓ).map Complex.re` is positive semidefinite and casts back to
`rdmPosMatrix k hk ℓ`. -/
theorem rdmPosMatrix_eq_map_ofReal_re_and_posSemidef {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ)
    (hodd : ∀ q : PauliString k, Odd (pauliYCount q) →
      ℓ (pauliMonomial (embedPauliString hk q)) = 0) :
    ((rdmPosMatrix k hk ℓ).map Complex.re).map ((↑) : ℝ → ℂ) = rdmPosMatrix k hk ℓ ∧
      ((rdmPosMatrix k hk ℓ).map Complex.re).PosSemidef := by
  refine ⟨?_, posSemidef_map_re (posSemidef_rdmPosMatrix_of_isState k hk hℓ)⟩
  ext σ τ; exact Complex.ext (by simp)
    (by simp [rdmPosMatrix_im_eq_zero_of_isState k hk hℓ hodd σ τ])

/-- Hamming weight (number of `1`-spins) of a `k`-qubit configuration `σ : SpinConfig k`. -/
def hammingWeight {k : ℕ} (σ : SpinConfig k) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun i : Fin k ↦ σ i = 1).card,
    Nat.lt_succ_of_le (by simpa using (Finset.univ.filter fun i : Fin k ↦ σ i = 1).card_le_univ)⟩
theorem hammingWeight_def {k : ℕ} (σ : SpinConfig k) :
    (hammingWeight σ).1 = (Finset.univ.filter fun i : Fin k ↦ σ i = 1).card := (rfl)

/-- Total `z`-magnetization operator `∑_{i=1}^k σ_i^z` on `k` spins (Section 5.1, L798). -/
noncomputable def totalMagZ (k : ℕ) : SpinMatrix k := ∑ i : Fin k, siteEmbed i (pauliMatrix .z)
theorem totalMagZ_def (k : ℕ) : totalMagZ k = ∑ i : Fin k, siteEmbed i (pauliMatrix .z) := (rfl)

/-- `totalMagZ k` is diagonal in the computational basis with eigenvalue
`k - 2 * hammingWeight σ`. -/
theorem totalMagZ_eq_diagonal (k : ℕ) : totalMagZ k = Matrix.diagonal fun σ : SpinConfig k ↦
    (k : ℂ) - 2 * ((hammingWeight σ).1 : ℂ) := by
  ext σ τ; rw [totalMagZ_def, Matrix.sum_apply, Matrix.diagonal_apply]
  have hz (a b : Fin 2) :
      pauliMatrix .z a b = if a = b then (if a = 1 then -1 else 1) else 0 := by
    fin_cases a <;> fin_cases b <;> simp [pauliMatrix_z]
  have hsite (i : Fin k) : siteEmbed i (pauliMatrix .z) σ τ =
      if σ = τ then (if σ i = 1 then (-1 : ℂ) else 1) else 0 := by
    rw [siteEmbed_apply, hz]; by_cases hστ : σ = τ
    · subst hστ; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hστ, ite_eq_right_iff]; intro ho
      rw [ite_eq_right_iff]; intro hst
      exact absurd (funext fun j ↦ if hj : j = i then hj ▸ hst else ho j hj) hστ
  simp_rw [hsite]; split_ifs with hστ
  · rw [show (∑ i : Fin k, (if σ i = 1 then (-1 : ℂ) else 1)) =
        ∑ i : Fin k, (1 - 2 * if σ i = 1 then (1 : ℂ) else 0) from
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one,
      ← Finset.mul_sum, Finset.sum_boole, hammingWeight_def]
  · simp

/-- Any matrix commuting with `totalMagZ k` vanishes between distinct Hamming-weight sectors. -/
theorem eq_zero_of_commute_totalMagZ {k : ℕ} {M : SpinMatrix k} (hM : Commute M (totalMagZ k))
    {σ τ : SpinConfig k} (h : hammingWeight σ ≠ hammingWeight τ) : M σ τ = 0 := by
  have hmul : (M * totalMagZ k) σ τ = (totalMagZ k * M) σ τ := congrArg (fun A ↦ A σ τ) hM.eq
  rw [totalMagZ_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at hmul
  have hdiff : ((hammingWeight σ).1 : ℂ) - ((hammingWeight τ).1 : ℂ) ≠ 0 := fun h0 ↦
    h (Fin.ext (by exact_mod_cast sub_eq_zero.mp h0))
  exact (mul_eq_zero.mp (by linear_combination hmul :
    2 * (((hammingWeight σ).1 : ℂ) - ((hammingWeight τ).1 : ℂ)) * M σ τ = 0)).resolve_left
    (mul_ne_zero (by norm_num) hdiff)

/-- **`U(1)` block-diagonalization (Section 5.1, L798):** a matrix commuting with `totalMagZ k`
is positive semidefinite iff each of its `k + 1` Hamming-weight blocks is PSD. -/
theorem posSemidef_iff_forall_sector_of_commute_totalMagZ {k : ℕ} {M : SpinMatrix k}
    (hM : Commute M (totalMagZ k)) :
    M.PosSemidef ↔ ∀ r : Fin (k + 1),
      (M.submatrix (Subtype.val : {σ : SpinConfig k // hammingWeight σ = r} → SpinConfig k)
        Subtype.val).PosSemidef :=
  posSemidef_iff_forall_submatrix_of_blockDiag hammingWeight
    fun _ _ h ↦ eq_zero_of_commute_totalMagZ hM h

/-- Exact dimension of the magnetization sector `hammingWeight σ = r`: `Nat.choose k r.1`. -/
theorem card_hammingWeight_sector (k : ℕ) (r : Fin (k + 1)) :
    Fintype.card {σ : SpinConfig k // hammingWeight σ = r} = Nat.choose k r.1 := by
  classical
  let e : {σ : SpinConfig k // hammingWeight σ = r} ≃
      ↥(Finset.powersetCard r.1 (Finset.univ : Finset (Fin k))) :=
    ⟨fun σ ↦ ⟨Finset.univ.filter fun i ↦ σ.1 i = 1,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [← hammingWeight_def, σ.2]⟩⟩,
     fun s ↦ ⟨fun i ↦ if i ∈ s.1 then 1 else 0, Fin.ext <| by
        rw [hammingWeight_def, show (Finset.univ.filter fun i : Fin k ↦
          (if i ∈ s.1 then (1 : Fin 2) else 0) = 1) = s.1 from by ext; simp]
        exact (Finset.mem_powersetCard.mp s.2).2⟩,
     fun σ ↦ Subtype.ext <| funext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize ha : σ.1 i = a; fin_cases a <;> simp,
     fun s ↦ Subtype.ext <| by ext; simp⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- A functional `ℓ` vanishing on `k`-subsystem `z`-commutators yields a `rdmPosMatrix`
commuting with `totalMagZ k`. -/
theorem commute_rdmPosMatrix_totalMagZ {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (hU1 : ∀ q : PauliString k,
      ℓ (embedPauliAlg hk ((∑ i : Fin k, sigma i .z) * pauliMonomial q -
        pauliMonomial q * (∑ i : Fin k, sigma i .z))) = 0) :
    Commute (rdmPosMatrix k hk ℓ) (totalMagZ k) := by
  let Z : PauliAlgebra k := ∑ i : Fin k, sigma i .z
  have hrepZ : pauliRep Z = totalMagZ k := by simp [Z, totalMagZ_def, map_sum, pauliRep_sigma]
  have htr_rdm (f : PauliAlgebra k) :
      (rdmPosMatrix k hk ℓ * pauliRep f).trace = (2 ^ k : ℂ) * ℓ (embedPauliAlg hk f) := by
    conv_lhs => rw [eq_sum_pauliCoeff f, map_sum]
    simp_rw [map_smul, rdmPosMatrix_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      trace_pauliRep_pauliMonomial_mul]
    rw [Finset.sum_congr rfl fun q _ ↦ Finset.sum_eq_single q (fun p _ hpq ↦ by simp [hpq.symm])
      (fun h ↦ absurd (Finset.mem_univ q) h)]
    simp only [↓reduceIte]
    conv_rhs => rw [eq_sum_pauliCoeff f, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp_rw [map_smul, smul_eq_mul, embedPauliAlg_pauliMonomial]; ring
  have hcomm_tr (q : PauliString k) :
      ((rdmPosMatrix k hk ℓ * totalMagZ k - totalMagZ k * rdmPosMatrix k hk ℓ) *
        pauliRep (pauliMonomial q)).trace = 0 := by
    rw [show ((rdmPosMatrix k hk ℓ * totalMagZ k - totalMagZ k * rdmPosMatrix k hk ℓ) *
          pauliRep (pauliMonomial q)).trace =
        (rdmPosMatrix k hk ℓ * pauliRep (Z * pauliMonomial q - pauliMonomial q * Z)).trace by
      rw [map_sub, map_mul, map_mul, hrepZ, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.mul_assoc (totalMagZ k), Matrix.trace_mul_comm (totalMagZ k),
        ← Matrix.mul_assoc, ← Matrix.mul_assoc], htr_rdm, hU1 q, mul_zero]
  let d := (pauliRepEquiv k).symm
    (rdmPosMatrix k hk ℓ * totalMagZ k - totalMagZ k * rdmPosMatrix k hk ℓ)
  have hc0 : d = 0 := by
    rw [eq_sum_pauliCoeff d]; refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [pauliCoeff_eq_trace_mul, pauliRep_pauliRepEquiv_symm, Matrix.trace_mul_comm, hcomm_tr q]
    simp
  exact sub_eq_zero.mp (by simpa [d] using congrArg pauliRep hc0)

/-- Computational-basis spin flip `σ ↦ fun i ↦ 1 - σ i`. -/
def spinFlip {k : ℕ} (σ : SpinConfig k) : SpinConfig k := fun i ↦ 1 - σ i
theorem spinFlip_def {k : ℕ} (σ : SpinConfig k) : spinFlip σ = fun i ↦ 1 - σ i := (rfl)
@[simp, grind =] theorem spinFlip_apply {k : ℕ} (σ : SpinConfig k) (i : Fin k) :
    spinFlip σ i = 1 - σ i := (rfl)
@[simp] theorem spinFlip_spinFlip {k : ℕ} (σ : SpinConfig k) : spinFlip (spinFlip σ) = σ := by
  ext i; rw [spinFlip_apply, spinFlip_apply]; generalize ha : σ i = a; fin_cases a <;> rfl

/-- Global spin-flip operator `∏_{i=1}^k σ_i^x` on `SpinMatrix k`. -/
noncomputable def globalSpinFlipX (k : ℕ) : SpinMatrix k :=
  ((List.finRange k).map fun i ↦ siteEmbed i (pauliMatrix .x)).prod
theorem globalSpinFlipX_def (k : ℕ) :
    globalSpinFlipX k = ((List.finRange k).map fun i ↦ siteEmbed i (pauliMatrix .x)).prod := (rfl)
theorem globalSpinFlipX_eq_tensorDiagMatrix (k : ℕ) :
    globalSpinFlipX k = tensorDiagMatrix (fun _ : Fin k ↦ pauliMatrix .x) := by
  rw [show globalSpinFlipX k = pauliRep (pauliMonomial (fun _ : Fin k ↦ some .x)) by
    rw [globalSpinFlipX_def, pauliMonomial_def, map_list_prod, List.map_map]
    congr 1; exact List.map_congr_left fun i _ ↦ by simp, pauliRep_pauliMonomial]; simp
@[simp, grind =] theorem globalSpinFlipX_apply {k : ℕ} (σ τ : SpinConfig k) :
    globalSpinFlipX k σ τ = if τ = spinFlip σ then 1 else 0 := by
  rw [globalSpinFlipX_eq_tensorDiagMatrix, tensorDiagMatrix_apply]
  have hx (i : Fin k) : pauliMatrix .x (σ i) (τ i) = if τ i = 1 - σ i then 1 else 0 := by
    rw [pauliMatrix_x]; generalize ha : σ i = a; generalize hb : τ i = b
    fin_cases a <;> fin_cases b <;> simp
  simp_rw [hx]; by_cases h : τ = spinFlip σ
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi)

theorem globalSpinFlipX_mul_mul_globalSpinFlipX {k : ℕ} (M : SpinMatrix k) :
    globalSpinFlipX k * M * globalSpinFlipX k = M.submatrix spinFlip spinFlip := by
  ext σ τ; simp only [Matrix.mul_apply, globalSpinFlipX_apply, Matrix.submatrix_apply]
  simp_rw [show ∀ u : SpinConfig k,
      (∑ x : SpinConfig k, (if x = spinFlip σ then (1 : ℂ) else 0) * M x u) = M (spinFlip σ) u
    from fun u ↦ by rw [Finset.sum_eq_single (spinFlip σ) (fun _ _ hx ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp]
  rw [Finset.sum_eq_single (spinFlip τ)
    (fun u _ hu ↦ by simp [show τ ≠ spinFlip u from fun h ↦ hu (by rw [h, spinFlip_spinFlip])])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

theorem hammingWeight_spinFlip {k : ℕ} (σ : SpinConfig k) :
    (hammingWeight (spinFlip σ)).1 = k - (hammingWeight σ).1 := by
  rw [hammingWeight_def, hammingWeight_def, show (Finset.univ.filter fun i : Fin k ↦
      spinFlip σ i = 1) = (Finset.univ.filter fun i : Fin k ↦ σ i = 1)ᶜ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      spinFlip_apply]; generalize ha : σ i = a; fin_cases a <;> simp,
    Finset.card_compl, Fintype.card_fin]

/-- Bijection between magnetization sector `r` and sector `k - r` via `spinFlip`. -/
def spinFlipSectorEquiv (k : ℕ) (r : Fin (k + 1)) :
    {σ : SpinConfig k // hammingWeight σ = r} ≃
      {σ : SpinConfig k //
        hammingWeight σ = ⟨k - r.1, Nat.lt_succ_of_le (Nat.sub_le k r.1)⟩} :=
  ⟨fun σ ↦ ⟨spinFlip σ.1, Fin.ext (by rw [hammingWeight_spinFlip, σ.2])⟩,
   fun τ ↦ ⟨spinFlip τ.1, Fin.ext (by
     have hle : r.1 ≤ k := Nat.lt_succ_iff.mp r.2; rw [hammingWeight_spinFlip, τ.2]; simp; omega)⟩,
   fun σ ↦ Subtype.ext (spinFlip_spinFlip σ.1), fun τ ↦ Subtype.ext (spinFlip_spinFlip τ.1)⟩



/-- Sign of a Pauli string `q` under `s_{yz} : (σ^x, σ^y, σ^z) ↦ (σ^x, -σ^y, -σ^z)`. -/
def pauliYZSign {k : ℕ} (q : PauliString k) : ℂ :=
  ∏ i : Fin k, if q i = some .y ∨ q i = some .z then (-1 : ℂ) else 1
theorem pauliYZSign_def {k : ℕ} (q : PauliString k) :
    pauliYZSign q = ∏ i : Fin k, if q i = some .y ∨ q i = some .z then (-1 : ℂ) else 1 := (rfl)

private lemma pauliYZSign_eq_modelSignSig {k : ℕ} (q : PauliString k) :
    pauliYZSign q = (((modelSignSig q).2.1 : ℤ) : ℂ) := by
  rw [pauliYZSign_def, modelSignSig_def]; dsimp only
  rw [stringSign_def, Units.coe_prod, Int.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    cases h : q i with | none => simp | some a => cases a <;> simp [sYZ_def]

theorem signFlipYZ_pauliMonomial_eq_pauliYZSign {k : ℕ} (q : PauliString k) :
    signFlipYZ k (pauliMonomial q) = pauliYZSign q • pauliMonomial q := by
  rw [signFlipYZ_pauliMonomial, pauliYZSign_eq_modelSignSig]

theorem signFlipYZ_embedPauliString {k N : ℕ} (hk : k ≤ N) (q : PauliString k) :
    signFlipYZ N (pauliMonomial (embedPauliString hk q)) =
      pauliYZSign q • pauliMonomial (embedPauliString hk q) := by
  have hhom : (signFlipYZ N).toStarAlgHom.comp (embedPauliAlg hk) =
      (embedPauliAlg hk).comp (signFlipYZ k).toStarAlgHom := by
    refine pauliAlgebra_hom_ext fun j a ↦ ?_; cases a <;> simp [sYZ_def]
  have hcomm := DFunLike.congr_fun hhom (pauliMonomial q)
  rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, embedPauliAlg_pauliMonomial] at hcomm
  change signFlipYZ N (pauliMonomial (embedPauliString hk q)) =
    embedPauliAlg hk (signFlipYZ k (pauliMonomial q)) at hcomm
  rw [hcomm, signFlipYZ_pauliMonomial_eq_pauliYZSign, map_smul, embedPauliAlg_pauliMonomial]

theorem globalSpinFlipX_mul_pauliRep_mul_globalSpinFlipX {k : ℕ} (f : PauliAlgebra k) :
    globalSpinFlipX k * pauliRep f * globalSpinFlipX k = pauliRep (signFlipYZ k f) := by
  have hunit : globalSpinFlipX k * globalSpinFlipX k = 1 := by
    rw [globalSpinFlipX_eq_tensorDiagMatrix, tensorDiagMatrix_mul]; simp [pauliMatrix_mul_self]
  have hherm : (globalSpinFlipX k)ᴴ = globalSpinFlipX k := by
    rw [show globalSpinFlipX k = pauliRep (pauliMonomial (fun _ : Fin k ↦ some .x)) by
        rw [globalSpinFlipX_def, pauliMonomial_def, map_list_prod, List.map_map]
        congr 1; exact List.map_congr_left fun i _ ↦ by simp,
      ← Matrix.star_eq_conjTranspose, ← map_star, star_pauliMonomial]
  let conjX : SpinMatrix k →⋆ₐ[ℂ] SpinMatrix k :=
    { toFun := fun M ↦ globalSpinFlipX k * M * globalSpinFlipX k
      map_one' := by simp [hunit]
      map_mul' := fun _ _ ↦ by
        simp only [mul_assoc]
        rw [← mul_assoc (globalSpinFlipX k) (globalSpinFlipX k), hunit, one_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one, hunit]
      map_star' := fun _ ↦ by simp [Matrix.star_eq_conjTranspose, hherm, mul_assoc] }
  have hhom : conjX.comp pauliRep = pauliRep.comp (signFlipYZ k).toStarAlgHom := by
    refine pauliAlgebra_hom_ext fun j a ↦ ?_
    simp only [StarAlgHom.comp_apply, pauliRep_sigma]
    change globalSpinFlipX k * siteEmbed j (pauliMatrix a) * globalSpinFlipX k =
      pauliRep (signFlipYZ k (sigma j a))
    rw [globalSpinFlipX_eq_tensorDiagMatrix, siteEmbed_eq_tensorDiagMatrix,
      tensorDiagMatrix_mul, tensorDiagMatrix_mul]
    have haxis : pauliMatrix .x * pauliMatrix a * pauliMatrix .x = match a with
        | .x => pauliMatrix .x | .y => -pauliMatrix .y | .z => -pauliMatrix .z := by
      cases a <;> [rw [pauliMatrix_mul_self, one_mul];
        rw [pauliMatrix_x_mul_y, Matrix.smul_mul, pauliMatrix_z_mul_x, smul_smul, Complex.I_mul_I,
          neg_one_smul];
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauliMatrix_x, pauliMatrix_z, Matrix.mul_apply, Fin.sum_univ_two])]
    rw [show (fun i : Fin k ↦ pauliMatrix .x *
          Function.update (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) j (pauliMatrix a) i *
          pauliMatrix .x) = Function.update (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) j
            (match a with
            | .x => pauliMatrix .x | .y => -pauliMatrix .y | .z => -pauliMatrix .z) from
        funext fun i ↦ by cases a <;> by_cases hij : i = j <;>
          simp [hij, haxis, pauliMatrix_mul_self]]
    cases a <;> simp [sYZ_def, ← siteEmbed_eq_tensorDiagMatrix]
  exact DFunLike.congr_fun hhom f

/-- Conjugating `rdmPosMatrix k hk ℓ` by `globalSpinFlipX k` corresponds to `s_{yz}` action on
`ℓ`. -/
theorem globalSpinFlipX_mul_rdmPosMatrix_mul_globalSpinFlipX {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    globalSpinFlipX k * rdmPosMatrix k hk ℓ * globalSpinFlipX k =
      rdmPosMatrix k hk (ℓ.comp (signFlipYZ N).toStarAlgHom.toAlgHom.toLinearMap) := by
  rw [rdmPosMatrix_def, rdmPosMatrix_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, globalSpinFlipX_mul_pauliRep_mul_globalSpinFlipX,
    signFlipYZ_pauliMonomial_eq_pauliYZSign, map_smul, smul_smul]
  change _ = ℓ (signFlipYZ N (pauliMonomial (embedPauliString hk q))) • pauliRep (pauliMonomial q)
  rw [signFlipYZ_embedPauliString, map_smul, smul_eq_mul, mul_comm]

/-- If `ℓ` is `s_{yz}`-invariant on `k`-subsystem strings, `rdmPosMatrix k hk ℓ` is invariant
under computational-basis spin flip `spinFlip`. -/
theorem rdmPosMatrix_submatrix_spinFlip_of_signFlipYZ {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (hsyz : ∀ q : PauliString k,
      ℓ (signFlipYZ N (pauliMonomial (embedPauliString hk q))) =
        ℓ (pauliMonomial (embedPauliString hk q))) :
    (rdmPosMatrix k hk ℓ).submatrix spinFlip spinFlip = rdmPosMatrix k hk ℓ := by
  rw [← globalSpinFlipX_mul_mul_globalSpinFlipX,
    globalSpinFlipX_mul_rdmPosMatrix_mul_globalSpinFlipX, rdmPosMatrix_def, rdmPosMatrix_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  change ℓ (signFlipYZ N (pauliMonomial (embedPauliString hk q))) • _ = _
  rw [hsyz q]

/-- If `M` is spin-flip invariant, sector `r` is positive semidefinite iff sector `k - r` is
positive semidefinite. -/
theorem posSemidef_sector_iff_sub_of_submatrix_spinFlip {k : ℕ} {M : SpinMatrix k}
    (hflip : M.submatrix spinFlip spinFlip = M) (r : Fin (k + 1)) :
    (M.submatrix (Subtype.val : {σ : SpinConfig k // hammingWeight σ = r} → SpinConfig k)
        Subtype.val).PosSemidef ↔
      (M.submatrix (Subtype.val : {σ : SpinConfig k // hammingWeight σ =
        ⟨k - r.1, Nat.lt_succ_of_le (Nat.sub_le k r.1)⟩} → SpinConfig k)
        Subtype.val).PosSemidef := by
  let e := spinFlipSectorEquiv k r
  rw [← Matrix.posSemidef_submatrix_equiv e]; refine iff_of_eq (congrArg Matrix.PosSemidef ?_)
  ext σ τ
  simpa [e, spinFlipSectorEquiv] using (congrArg (fun A : SpinMatrix k ↦ A σ.1 τ.1) hflip).symm

/-- **`U(1)` + spin-flip sector halving:** for a `SpinMatrix k` commuting with `totalMagZ k` and
invariant under `spinFlip`, positive semidefiniteness reduces to sectors `2 * r.1 ≤ k`. -/
theorem posSemidef_iff_half_sectors_of_commute_totalMagZ_of_spinFlip {k : ℕ} {M : SpinMatrix k}
    (hU1 : Commute M (totalMagZ k)) (hflip : M.submatrix spinFlip spinFlip = M) :
    M.PosSemidef ↔ ∀ r : Fin (k + 1), 2 * r.1 ≤ k →
      (M.submatrix (Subtype.val : {σ : SpinConfig k // hammingWeight σ = r} → SpinConfig k)
        Subtype.val).PosSemidef := by
  rw [posSemidef_iff_forall_sector_of_commute_totalMagZ hU1]
  refine ⟨fun h r _ ↦ h r, fun h r ↦ ?_⟩
  by_cases hr : 2 * r.1 ≤ k
  · exact h r hr
  · exact (posSemidef_sector_iff_sub_of_submatrix_spinFlip hflip r).mpr
      (h ⟨k - r.1, Nat.lt_succ_of_le (Nat.sub_le k r.1)⟩ (by dsimp; omega))

/-- Combined `U(1)` and `s_{yz}` sector reduction for `rdmPosMatrix k hk ℓ` (Section 5.1, L798).
-/
theorem posSemidef_rdmPosMatrix_iff_half_sectors {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (hU1 : ∀ q : PauliString k,
      ℓ (embedPauliAlg hk ((∑ i : Fin k, sigma i .z) * pauliMonomial q -
        pauliMonomial q * (∑ i : Fin k, sigma i .z))) = 0)
    (hsyz : ∀ q : PauliString k,
      ℓ (signFlipYZ N (pauliMonomial (embedPauliString hk q))) =
        ℓ (pauliMonomial (embedPauliString hk q))) :
    (rdmPosMatrix k hk ℓ).PosSemidef ↔ ∀ r : Fin (k + 1), 2 * r.1 ≤ k →
      ((rdmPosMatrix k hk ℓ).submatrix
        (Subtype.val : {σ : SpinConfig k // hammingWeight σ = r} → SpinConfig k)
        Subtype.val).PosSemidef :=
  posSemidef_iff_half_sectors_of_commute_totalMagZ_of_spinFlip
    (commute_rdmPosMatrix_totalMagZ k hk ℓ hU1)
    (rdmPosMatrix_submatrix_spinFlip_of_signFlipYZ k hk ℓ hsyz)

end ReducedDensityAndU1

end Papers.arxiv_2604_01555
