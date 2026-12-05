module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Schwiering, Timo Ziegler, Lennart
   Binkowski, Benjamin Sambale, "Exhaustive and feasible parametrisation with applications to
   the travelling salesperson problem", arXiv:2604.24297, https://arxiv.org/abs/2604.24297.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange

/-!
# Core Definitions for Exhaustive and Feasible Parametrisation

This module defines the fundamental notions from Section 4 of Schwiering, Ziegler, Binkowski,
and Sambale (`arXiv:2604.24297`):

* `Papers.arxiv_2604_24297.zeroBits`: the all-zero `m`-bit string `|0⟩`.
* `Papers.arxiv_2604_24297.feasibleSubspace`: the feasible subspace
  `ℱ = span_ℂ { |x⟩ : x ∈ F } ⊆ ℂ^{{0,1}^m}`.
* `Papers.arxiv_2604_24297.IsExhaustivelyParametrised`: Definition 1
  (`definition:ExhaustivelyParametrisedCircuit`, `main.tex:494-498`).
* `Papers.arxiv_2604_24297.IsFeasibilityRespecting`: Definition 2
  (`definition:FeasibilityRespectingCircuit`, `main.tex:506-510`).
* `Papers.arxiv_2604_24297.seqProd`, `Papers.arxiv_2604_24297.IsGeneratingSequence`,
  `Papers.arxiv_2604_24297.IsInvolutionSequence`: Definition 3 (`main.tex:514-518`) and
  involution sequences in an arbitrary group.

## Main results

* `Papers.arxiv_2604_24297.inner_ket_eq_ofLp`,
  `Papers.arxiv_2604_24297.inner_ket_ket`: computational basis extraction and orthonormality.
* `Papers.arxiv_2604_24297.isFeasibilityRespecting_iff_mem_feasibleSubspace`: a parametrised
  circuit is feasibility-respecting iff every prepared state `V(θ) |0⟩` lies in `ℱ`.
* `Papers.arxiv_2604_24297.IsExhaustivelyParametrised.exists_optimal_params`: an exhaustively
  parametrised circuit reaches every feasible minimiser with unit probability.
* `Papers.arxiv_2604_24297.IsGeneratingSequence.card_le_two_pow`: any generating sequence of
  length `d` for a finite group `G` satisfies `|G| ≤ 2 ^ d`.
-/

public section

namespace Papers.arxiv_2604_24297

open Cslib.Quantum Matrix

/-! ### Computational basis and feasible subspace -/

/-- The all-zero `m`-bit string `0^m ∈ {0, 1}^m`. -/
def zeroBits (m : ℕ) : Fin m → Bool :=
  Function.const (Fin m) false

/-- Every coordinate of `zeroBits m` is `false`. -/
@[simp] theorem zeroBits_apply (m : ℕ) (i : Fin m) :
    zeroBits m i = false := by
  rfl

/-- The feasible subspace `ℱ = span_ℂ { |x⟩ : x ∈ F }` inside the `m`-qubit register
`Qubits m = ℂ^{{0,1}^m}` (`main.tex:366`). -/
noncomputable def feasibleSubspace {m : ℕ} (F : Set (Fin m → Bool)) : Submodule ℂ (Qubits m) :=
  Submodule.span ℂ (ket '' F)

/-- Taking the inner product with a computational basis state `|x⟩` extracts the `x`-th amplitude:
`⟨x | ψ⟩ = ψ_x`. -/
@[simp] theorem inner_ket_eq_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι) (ψ : EuclideanSpace ℂ ι) :
    inner ℂ (ket x) ψ = ψ.ofLp x := by
  simp only [PiLp.inner_apply, ket_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Computational basis states are orthonormal: `⟨x | y⟩ = δ_{x, y}`. -/
theorem inner_ket_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    inner ℂ (ket x) (ket y) = if x = y then 1 else 0 := by
  rw [inner_ket_eq_ofLp, ket_apply]

/-- A basis state `|x⟩` belongs to `feasibleSubspace F` whenever `x ∈ F`. -/
theorem ket_mem_feasibleSubspace {m : ℕ} {F : Set (Fin m → Bool)} {x : Fin m → Bool}
    (hx : x ∈ F) : ket x ∈ feasibleSubspace F :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- A state `ψ : Qubits m` belongs to the feasible subspace `ℱ` if and only if all amplitudes
outside `F` vanish. -/
theorem mem_feasibleSubspace_iff {m : ℕ} {F : Set (Fin m → Bool)} {ψ : Qubits m} :
    ψ ∈ feasibleSubspace F ↔ ∀ x : Fin m → Bool, x ∉ F → ψ.ofLp x = 0 := by
  classical
  constructor
  · intro hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨y, hy, rfl⟩ x hx
      rw [ket_apply]
      have hxy : x ≠ y := fun h => hx (h ▸ hy)
      simp [hxy]
    · intro x _
      simp
    · intro u v _ _ hu hv x hx
      simp [hu x hx, hv x hx]
    · intro c u _ hu x hx
      simp [hu x hx]
  · intro hzero
    rw [← sum_smul_ket ψ]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : x ∈ F
    · exact Submodule.smul_mem _ _ (ket_mem_feasibleSubspace hx)
    · rw [hzero x hx, zero_smul]
      exact Submodule.zero_mem _

/-- A unitary that sends every feasible basis state `|x⟩` (`x ∈ F`) into `ℱ` leaves `ℱ`
invariant. -/
theorem maps_feasibleSubspace_of_ket {m : ℕ} {F : Set (Fin m → Bool)}
    {U : unitaryGroup (Fin m → Bool) ℂ}
    (hU : ∀ x : F, unitaryEquiv U (ket x.1) ∈ feasibleSubspace F) :
    ∀ ψ ∈ feasibleSubspace F, unitaryEquiv U ψ ∈ feasibleSubspace F := by
  intro ψ hψ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨x, hx, rfl⟩
    exact hU ⟨x, hx⟩
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ c hu

/-- A unitary matrix on `m` qubits applied to `|x⟩` has `y`-th amplitude equal to its `(y, x)`
entry. -/
@[simp] theorem unitaryEquiv_ket_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (x y : ι) :
    (unitaryEquiv U (ket x)).ofLp y = (U : Matrix ι ι ℂ) y x := by
  simp [unitaryEquiv_apply, mulVec, dotProduct]

/-! ### Exhaustively parametrised and feasibility-respecting circuits -/

/-- **Definition 1 (`definition:ExhaustivelyParametrisedCircuit`, `main.tex:494-498`).**
A parametrised `m`-qubit unitary family `V : (Fin d → ℝ) → unitaryGroup (Fin m → Bool) ℂ` is
*exhaustively parametrised* for a feasible subset `F ⊆ {0, 1}^m` if for every `x ∈ F` there exists
`θ : Fin d → ℝ` such that `|⟨x | V(θ) | 0⟩| = 1`. -/
def IsExhaustivelyParametrised {m d : ℕ} (F : Set (Fin m → Bool))
    (V : (Fin d → ℝ) → unitaryGroup (Fin m → Bool) ℂ) : Prop :=
  ∀ x ∈ F, ∃ θ : Fin d → ℝ,
    ‖inner ℂ (ket x) (unitaryEquiv (V θ) (ket (zeroBits m)))‖ = 1

/-- Characterization of `IsExhaustivelyParametrised`. -/
theorem isExhaustivelyParametrised_iff {m d : ℕ} {F : Set (Fin m → Bool)}
    {V : (Fin d → ℝ) → unitaryGroup (Fin m → Bool) ℂ} :
    IsExhaustivelyParametrised F V ↔
      ∀ x ∈ F, ∃ θ : Fin d → ℝ,
        ‖inner ℂ (ket x) (unitaryEquiv (V θ) (ket (zeroBits m)))‖ = 1 :=
  Iff.rfl

/-- **Definition 2 (`definition:FeasibilityRespectingCircuit`, `main.tex:506-510`).**
A parametrised `m`-qubit unitary family `V : (Fin d → ℝ) → unitaryGroup (Fin m → Bool) ℂ` is
*feasibility-respecting* for a feasible subset `F ⊆ {0, 1}^m` if for every infeasible string
`x ∉ F` and every parameter vector `θ : Fin d → ℝ`, `⟨x | V(θ) | 0⟩ = 0`. -/
def IsFeasibilityRespecting {m d : ℕ} (F : Set (Fin m → Bool))
    (V : (Fin d → ℝ) → unitaryGroup (Fin m → Bool) ℂ) : Prop :=
  ∀ x : Fin m → Bool, x ∉ F → ∀ θ : Fin d → ℝ,
    inner ℂ (ket x) (unitaryEquiv (V θ) (ket (zeroBits m))) = 0

/-- Characterization of `IsFeasibilityRespecting`. -/
theorem isFeasibilityRespecting_iff {m d : ℕ} {F : Set (Fin m → Bool)}
    {V : (Fin d → ℝ) → unitaryGroup (Fin m → Bool) ℂ} :
    IsFeasibilityRespecting F V ↔
      ∀ x : Fin m → Bool, x ∉ F → ∀ θ : Fin d → ℝ,
        inner ℂ (ket x) (unitaryEquiv (V θ) (ket (zeroBits m))) = 0 :=
  Iff.rfl

/-- A parametrised circuit is feasibility-respecting iff every prepared state `V(θ) |0⟩` lies in
the feasible subspace `ℱ` (`main.tex:509, 563`). -/
theorem isFeasibilityRespecting_iff_mem_feasibleSubspace {m d : ℕ} (F : Set (Fin m → Bool))
    (V : (Fin d → ℝ) → unitaryGroup (Fin m → Bool) ℂ) :
    IsFeasibilityRespecting F V ↔
      ∀ θ : Fin d → ℝ, unitaryEquiv (V θ) (ket (zeroBits m)) ∈ feasibleSubspace F := by
  simp only [IsFeasibilityRespecting, inner_ket_eq_ofLp, mem_feasibleSubspace_iff]
  exact ⟨fun h θ x hx => h x hx θ, fun h x hx θ => h θ x hx⟩

/-- The diagonal objective Hamiltonian `C ∈ ℒ(ℂ^{{0,1}^m})` associated to a classical objective
function `c : (Fin m → Bool) → ℝ`, acting by `C |x⟩ = c(x) |x⟩` (`main.tex:350`). -/
noncomputable def objectiveHamiltonian {m : ℕ} (c : (Fin m → Bool) → ℝ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.diagonal fun x => (c x : ℂ)

/-- The objective Hamiltonian acts diagonally on computational basis states:
`C |x⟩ = c(x) |x⟩` (`main.tex:350`). -/
@[simp] theorem objectiveHamiltonian_mulVec_ket {m : ℕ} (c : (Fin m → Bool) → ℝ)
    (x : Fin m → Bool) :
    toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (objectiveHamiltonian c) (ket x) =
      (c x : ℂ) • ket x := by
  ext y
  change (objectiveHamiltonian c *ᵥ (ket x).ofLp) y = (c x : ℂ) * (ket x).ofLp y
  by_cases hyx : y = x <;> simp [objectiveHamiltonian, Matrix.mulVec_diagonal, hyx]

/-- An amplitude `|⟨x | ψ⟩| = 1` on a unit state `ψ` means `ψ` equals `|x⟩` up to a unit global
phase. -/
theorem eq_smul_ket_of_norm_inner_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {x : ι}
    (hinner : ‖inner ℂ (ket x) ψ‖ = 1) :
    ψ = (ψ.ofLp x) • ket x := by
  rw [inner_ket_eq_ofLp] at hinner
  have hprob : measureProb ψ {x} = 1 := by
    simp [measureProb, hinner]
  ext y
  by_cases hy : y = x
  · subst hy
    simp
  · have hzero : ψ.ofLp y = 0 :=
      ofLp_eq_zero_of_measureProb_eq_one hψ hprob (by simp [hy])
    simp [hzero, hy]

/-- If `V` is exhaustively parametrised for `F`, then for any objective function `c` and any
feasible minimiser `x* ∈ F`, there exist parameters `θ` reaching `|x*⟩` with probability `1`
whose objective Hamiltonian expectation value attains the minimum `c x*` (`main.tex:351, 500`). -/
theorem IsExhaustivelyParametrised.exists_optimal_params {m d : ℕ} {F : Set (Fin m → Bool)}
    {V : (Fin d → ℝ) → unitaryGroup (Fin m → Bool) ℂ}
    (hV : IsExhaustivelyParametrised F V)
    {c : (Fin m → Bool) → ℝ} {xStar : Fin m → Bool}
    (hxStar : xStar ∈ F) (hmin : ∀ y ∈ F, c xStar ≤ c y) :
    ∃ θ : Fin d → ℝ,
      let ψ := unitaryEquiv (V θ) (ket (zeroBits m))
      measureProb ψ {xStar} = 1 ∧
        ∀ y ∈ F,
          (inner ℂ ψ
            (toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (objectiveHamiltonian c) ψ)).re ≤ c y := by
  obtain ⟨θ, hθ⟩ := hV xStar hxStar
  refine ⟨θ, ?_, ?_⟩
  · rw [inner_ket_eq_ofLp] at hθ
    simp only [measureProb, Finset.sum_singleton]
    rw [hθ]
    norm_num
  · intro y hy
    set ψ := unitaryEquiv (V θ) (ket (zeroBits m))
    have hψ_norm : ‖ψ‖ = 1 := by
      simp [ψ]
    have hψ_eq : ψ = (ψ.ofLp xStar) • ket xStar :=
      eq_smul_ket_of_norm_inner_eq_one hψ_norm hθ
    have hamp : ‖ψ.ofLp xStar‖ = 1 := by
      simpa [inner_ket_eq_ofLp] using hθ
    have hexp :
        inner ℂ ψ
          (toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (objectiveHamiltonian c) ψ) =
        (c xStar : ℂ) := by
      conv_lhs => rw [hψ_eq]
      rw [map_smul, objectiveHamiltonian_mulVec_ket, smul_comm, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_ket_ket]
      simp only [↓reduceIte, mul_one]
      have hconj : (starRingEnd ℂ) (ψ.ofLp xStar) * ψ.ofLp xStar = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hamp]
        norm_num
      calc (starRingEnd ℂ) (ψ.ofLp xStar) * ((c xStar : ℂ) * ψ.ofLp xStar)
          = (c xStar : ℂ) * ((starRingEnd ℂ) (ψ.ofLp xStar) * ψ.ofLp xStar) := by ring
        _ = (c xStar : ℂ) := by rw [hconj, mul_one]
    rw [hexp, Complex.ofReal_re]
    exact hmin y hy

/-! ### Generating sequences in groups -/

/-- The ordered product `h_d^{b_d} ⋯ h_2^{b_2} h_1^{b_1}` of a finite sequence `h : Fin d → G`
controlled by a bit string `b : Fin d → Bool`, with `h 0` acting rightmost (`main.tex:517`). -/
def seqProd {G : Type*} [Monoid G] : {d : ℕ} → (Fin d → G) → (Fin d → Bool) → G
  | 0, _, _ => 1
  | d + 1, h, b =>
      (if b (Fin.last d) then h (Fin.last d) else 1) *
        seqProd (fun i => h i.castSucc) (fun i => b i.castSucc)

/-- `seqProd` on the empty sequence is `1`. -/
@[simp] theorem seqProd_zero {G : Type*} [Monoid G] (h : Fin 0 → G) (b : Fin 0 → Bool) :
    seqProd h b = 1 := by
  rfl

/-- `seqProd` peels off the last element on the left. -/
theorem seqProd_succ {G : Type*} [Monoid G] {d : ℕ} (h : Fin (d + 1) → G)
    (b : Fin (d + 1) → Bool) :
    seqProd h b =
      (if b (Fin.last d) then h (Fin.last d) else 1) *
        seqProd (fun i => h i.castSucc) (fun i => b i.castSucc) := by
  rfl

/-- `seqProd` respects `MonoidHom`. -/
theorem map_seqProd {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) :
    ∀ {d : ℕ} (h : Fin d → G) (b : Fin d → Bool),
      f (seqProd h b) = seqProd (f ∘ h) b
  | 0, _, _ => by simp [seqProd_zero]
  | d + 1, h, b => by
      simp only [seqProd_succ, map_mul, map_seqProd f]
      congr 1
      split_ifs <;> simp

/-- `seqProd` on the all-false bit string is `1`. -/
theorem seqProd_false {G : Type*} [Monoid G] :
    ∀ {d : ℕ} (h : Fin d → G), seqProd h (fun _ => false) = 1
  | 0, _ => by simp [seqProd_zero]
  | d + 1, h => by
      simp [seqProd_succ, seqProd_false]

/-- `seqProd` of a concatenated sequence `Fin.append u v` equals the product of the second half
on the left and the first half on the right. -/
theorem seqProd_append {G : Type*} [Monoid G] {t : ℕ} (u : Fin t → G) (bu : Fin t → Bool) :
    ∀ {s : ℕ} (v : Fin s → G) (bv : Fin s → Bool),
      seqProd (Fin.append u v) (Fin.append bu bv) = seqProd v bv * seqProd u bu
  | 0, v, bv => by
      have h1 : Fin.append u v = u := by
        ext i
        exact Fin.append_left u v i
      have h2 : Fin.append bu bv = bu := by
        ext i
        exact Fin.append_left bu bv i
      rw [h1, h2, seqProd_zero, one_mul]
  | s + 1, v, bv => by
      change (if Fin.append bu bv (Fin.last (t + s)) = true then
          Fin.append u v (Fin.last (t + s)) else 1) *
          seqProd (fun i : Fin (t + s) => Fin.append u v i.castSucc)
            (fun i : Fin (t + s) => Fin.append bu bv i.castSucc) = _
      rw [seqProd_succ, mul_assoc]
      have hlast_h : Fin.append u v (Fin.last (t + s)) = v (Fin.last s) := by
        change Fin.append u v (Fin.natAdd t (Fin.last s)) = v (Fin.last s)
        exact Fin.append_right u v (Fin.last s)
      have hlast_b : Fin.append bu bv (Fin.last (t + s)) = bv (Fin.last s) := by
        change Fin.append bu bv (Fin.natAdd t (Fin.last s)) = bv (Fin.last s)
        exact Fin.append_right bu bv (Fin.last s)
      have hcast_h : (fun i : Fin (t + s) => Fin.append u v i.castSucc) =
          Fin.append u (fun i : Fin s => v i.castSucc) := by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · have : (Fin.castAdd s a).castSucc = Fin.castAdd (s + 1) a := rfl
          rw [this, Fin.append_left, Fin.append_left]
        · have : (Fin.natAdd t b).castSucc = Fin.natAdd t b.castSucc := by
            ext; simp
          rw [this, Fin.append_right, Fin.append_right]
      have hcast_b : (fun i : Fin (t + s) => Fin.append bu bv i.castSucc) =
          Fin.append bu (fun i : Fin s => bv i.castSucc) := by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · have : (Fin.castAdd s a).castSucc = Fin.castAdd (s + 1) a := rfl
          rw [this, Fin.append_left, Fin.append_left]
        · have : (Fin.natAdd t b).castSucc = Fin.natAdd t b.castSucc := by
            ext; simp
          rw [this, Fin.append_right, Fin.append_right]
      rw [hlast_h, hlast_b, hcast_h, hcast_b, seqProd_append u bu]

/-- `seqProd` agrees with `List.prod` over the reversed `finRange` list. -/
theorem seqProd_eq_list_prod {G : Type*} [Monoid G] :
    ∀ {d : ℕ} (h : Fin d → G) (b : Fin d → Bool),
      seqProd h b =
        ((List.finRange d).reverse.map fun i => if b i then h i else 1).prod
  | 0, _, _ => by simp [seqProd_zero]
  | d + 1, h, b => by
      rw [seqProd_succ, seqProd_eq_list_prod, List.finRange_succ_last, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons]
      simp only [List.map_reverse, List.map_map, Function.comp_def]

/-- **Definition 3 (`main.tex:514-518`).**
A sequence `h : Fin d → G` in a group `G` is a *generating sequence* for `G` if every `g ∈ G`
can be written as `g = h_d^{b_d} ⋯ h_2^{b_2} h_1^{b_1}` for some `b : Fin d → Bool`. -/
def IsGeneratingSequence {G : Type*} [Group G] {d : ℕ} (h : Fin d → G) : Prop :=
  ∀ g : G, ∃ b : Fin d → Bool, seqProd h b = g

/-- Characterization of `IsGeneratingSequence`. -/
theorem isGeneratingSequence_iff {G : Type*} [Group G] {d : ℕ} {h : Fin d → G} :
    IsGeneratingSequence h ↔ ∀ g : G, ∃ b : Fin d → Bool, seqProd h b = g :=
  Iff.rfl

/-- A sequence `h : Fin d → G` consists of involutions if `h i * h i = 1` for every `i`. -/
def IsInvolutionSequence {G : Type*} [Monoid G] {d : ℕ} (h : Fin d → G) : Prop :=
  ∀ i : Fin d, h i * h i = 1

/-- Characterization of `IsInvolutionSequence`. -/
theorem isInvolutionSequence_iff {G : Type*} [Monoid G] {d : ℕ} {h : Fin d → G} :
    IsInvolutionSequence h ↔ ∀ i : Fin d, h i * h i = 1 :=
  Iff.rfl

/-- Every element of an involution sequence squares to `1`. -/
theorem IsInvolutionSequence.mul_self {G : Type*} [Monoid G] {d : ℕ} {h : Fin d → G}
    (hh : IsInvolutionSequence h) (i : Fin d) : h i * h i = 1 :=
  hh i

/-- Every element of an involution sequence equals its own inverse. -/
theorem IsInvolutionSequence.inv_eq {G : Type*} [Group G] {d : ℕ} {h : Fin d → G}
    (hh : IsInvolutionSequence h) (i : Fin d) : (h i)⁻¹ = h i :=
  inv_eq_of_mul_eq_one_left (hh i)

/-- The empty sequence is a generating sequence for any subsingleton group (in particular `S_0`
and `S_1`, `main.tex:729`). -/
theorem isGeneratingSequence_empty {G : Type*} [Group G] [Subsingleton G] (h : Fin 0 → G) :
    IsGeneratingSequence h := fun g =>
  ⟨fun i => i.elim0, Subsingleton.elim _ g⟩

/-- Information-theoretic lower bound (`main.tex:735`): any generating sequence of length `d`
for a finite group `G` satisfies `|G| ≤ 2 ^ d`. -/
theorem IsGeneratingSequence.card_le_two_pow {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {h : Fin d → G} (hh : IsGeneratingSequence h) :
    Fintype.card G ≤ 2 ^ d := by
  have hsurj : Function.Surjective (seqProd h) := hh
  calc Fintype.card G ≤ Fintype.card (Fin d → Bool) := Fintype.card_le_of_surjective _ hsurj
    _ = 2 ^ d := by simp

end Papers.arxiv_2604_24297
