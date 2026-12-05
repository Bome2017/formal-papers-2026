module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.AdaptedBasis
public import Papers.arxiv_2608_13972.AlgRAM
public import Papers.arxiv_2608_13972.BuildingBusemann
public import Papers.arxiv_2608_13972.Formulation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Basis/Building Bridge and Zero-Penalty Recovery (Lemma 3.4)

Formalizes the executable bridge between invertible basis matrices with rational coordinates
`(V, p)` and points of `EuclideanBuilding K n`, the `O(n log n)` sorting primitive
`sortBasisPairProg`, and **Lemma 3.4** (`lem:recover`, `main.tex:804-835`) of Hiroshi Hirai,
*Horospherically convex optimization for fractional subspace packing and its applications*
(`arXiv:2608.13972`).

## Main definitions

* `Papers.arxiv_2608_13972.basisOfMatrix`: ordered basis formed by columns of an invertible `V`.
* `Papers.arxiv_2608_13972.buildingPointOfMatrix`: building point `(p, X(V)) ∈ B(K^n)`.
* `Papers.arxiv_2608_13972.sortBasisPairProg`: `O(n log n)` rational sorting of `(U, p)`.
* `Papers.arxiv_2608_13972.recoverZeroPenaltyProg`: executable `O(m n³)` algorithm for Lemma 3.4.

## Main results

* `Papers.arxiv_2608_13972.sortBasisPairProg_spec`,
  `Papers.arxiv_2608_13972.ratOps_sortBasisPairProg_le`.
* `Papers.arxiv_2608_13972.recoverZeroPenaltyProg_spec`: correctness of Lemma 3.4 (`eqn:modify`).
* `Papers.arxiv_2608_13972.fieldOps_recoverZeroPenaltyProg_le`: `≤ 14 * m * n³` field ops.
* `Papers.arxiv_2608_13972.ratOps_recoverZeroPenaltyProg_le`: `≤ m * (n * ⌈log₂ n⌉ + n + 3)` rat
  ops.
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix EuclideanBuilding

/-! ### Executable basis/building bridge and `O(n log n)` sorting -/

section RecoverAlgorithm

/-- Helper ensuring exact syntactic `Antitone` type when casting rational vectors to `ℝ`. -/
theorem antitone_ratCast {n : ℕ} {p : Fin n → ℚ} (hp : Antitone p) :
    Antitone (fun i : Fin n => (p i : ℝ)) :=
  fun _ _ hij => Rat.cast_mono (hp hij)

/-- The ordered basis of `Fin n → K'` formed by the columns of an invertible `n × n` matrix `V`. -/
noncomputable def basisOfMatrix {K' : Type*} [Field K'] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det) :
    Module.Basis (Fin n) K' (Fin n → K') :=
  Module.Basis.mk
    (v := fun j r => V r j)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul : V *ᵥ g = 0 := by
        funext r
        have := congrFun hg r
        simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      have hinv := congrArg (V⁻¹ *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact congrFun hinv)
    (by
      intro v _
      have hv : v = ∑ j : Fin n, (V⁻¹ *ᵥ v) j • (fun r => V r j) := by
        funext r
        have h1 : (V *ᵥ (V⁻¹ *ᵥ v)) r = v r := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec]
        simpa [Matrix.mulVec, dotProduct, mul_comm] using h1.symm
      rw [hv]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

@[simp] theorem basisOfMatrix_apply {K' : Type*} [Field K'] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det) (j r : Fin n) :
    basisOfMatrix V hV j r = V r j := by
  simp [basisOfMatrix]

/-- Building point `(p, X(V)) ∈ B(K'^n)` encoded by an invertible basis matrix `V` and an antitone
rational vector `p : Fin n → ℚ`. -/
noncomputable def buildingPointOfMatrix {K' : Type*} [Field K'] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det)
    (p : Fin n → ℚ) (hp : Antitone p) : EuclideanBuilding K' n :=
  ofPair (fun i => (p i : ℝ)) (antitone_ratCast hp) (CompleteFlag.ofBasis (basisOfMatrix V hV))

@[simp] theorem vec_buildingPointOfMatrix {K' : Type*} [Field K'] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det)
    (p : Fin n → ℚ) (hp : Antitone p) (i : Fin n) :
    (buildingPointOfMatrix V hV p hp).vec i = (p i : ℝ) := by
  unfold buildingPointOfMatrix
  rw [vec_ofPair]

theorem buildingPointOfMatrix_eq_apartmentMap {K' : Type*} [Field K'] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det)
    (p : Fin n → ℚ) (hp : Antitone p) :
    buildingPointOfMatrix V hV p hp =
      apartmentMap (basisOfMatrix V hV) (WithLp.toLp 2 fun i => (p i : ℝ)) := by
  have hanti : Antitone (fun i : Fin n =>
      (WithLp.toLp 2 fun j : Fin n => (p j : ℝ) : EuclideanSpace ℝ (Fin n))
        (Equiv.refl _ i)) := fun _ _ hij => Rat.cast_mono (hp hij)
  unfold buildingPointOfMatrix
  rw [apartmentMap_eq_of_antitone (basisOfMatrix V hV) _ hanti, ofPair_eq, ofPair_eq]
  apply mk_eq_mk_of_rel
  exact ⟨rfl, fun i _ _ => by simp⟩

/-- Recovery of a finitely supported dual measure `λ` (`eqn:recover`) directly from `(V, p)`. -/
noncomputable def dualFinsuppOfMatrix {K' : Type*} [Field K'] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det)
    (p : Fin n → ℚ) (hp : Antitone p) : Submodule K' (Fin n → K') →₀ ℝ :=
  dualFinsuppOfRep ⟨fun i => (p i : ℝ), antitone_ratCast hp,
    CompleteFlag.ofBasis (basisOfMatrix V hV)⟩

theorem dualFinsuppOfMatrix_hittingObj {K' : Type*} [Field K'] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det)
    (p : Fin n → ℚ) (hp : Antitone p) :
    hittingObj (dualFinsuppOfMatrix V hV p hp) =
      busemannNegTop K' n (buildingPointOfMatrix V hV p hp) := by
  unfold dualFinsuppOfMatrix
  rw [dualFinsuppOfRep_hittingObj, busemannNegTop_eq]
  refine Finset.sum_congr rfl fun i _ => by rw [vec_buildingPointOfMatrix]

theorem dualFinsuppOfMatrix_subspace {K' : Type*} [Field K'] {n : ℕ}
    (S : Submodule K' (Fin n → K'))
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det)
    (p : Fin n → ℚ) (hp : Antitone p) :
    ∑ X ∈ (dualFinsuppOfMatrix V hV p hp).support,
        (Module.finrank K' (S ⊓ X : Submodule K' (Fin n → K')) : ℝ) *
          dualFinsuppOfMatrix V hV p hp X =
      -busemannSubspace S (buildingPointOfMatrix V hV p hp) := by
  unfold dualFinsuppOfMatrix buildingPointOfMatrix
  rw [dualFinsuppOfRep_subspace, busemannSubspace_eq, ofPair_eq, neg_neg]

theorem buildingPointOfMatrix_eq_of_flag_eq {K' : Type*} [Field K'] {n : ℕ}
    {V U : Matrix (Fin n) (Fin n) K'} (hV : IsUnit V.det) (hU : IsUnit U.det)
    (p : Fin n → ℚ) (hp : Antitone p)
    (hflag : CompleteFlag.ofBasis (basisOfMatrix V hV) =
      CompleteFlag.ofBasis (basisOfMatrix U hU)) :
    buildingPointOfMatrix V hV p hp = buildingPointOfMatrix U hU p hp := by
  unfold buildingPointOfMatrix
  rw [hflag]

theorem buildingPointOfMatrix_zero_eq {K' : Type*} [Field K'] {n : ℕ}
    (hV : IsUnit (1 : Matrix (Fin n) (Fin n) K').det)
    (hp : Antitone (fun _ : Fin n => (0 : ℚ))) :
    buildingPointOfMatrix (1 : Matrix (Fin n) (Fin n) K') hV
      (fun _ : Fin n => (0 : ℚ)) hp = zero K' n := by
  have h1 : buildingPointOfMatrix (1 : Matrix (Fin n) (Fin n) K') hV
      (fun _ : Fin n => (0 : ℚ)) hp =
      mk ⟨fun i => ((0 : ℚ) : ℝ), antitone_ratCast hp,
        CompleteFlag.ofBasis (basisOfMatrix 1 hV)⟩ := by
    unfold buildingPointOfMatrix
    exact ofPair_eq _ _ _
  have h2 : zero K' n = mk ⟨0, fun _ _ _ => le_rfl, CompleteFlag.standard K' n⟩ :=
    (zero_eq (K := K') (n := n)).trans (ofPair_eq _ _ _)
  rw [h1, h2]
  apply mk_eq_mk_of_rel
  exact ⟨funext fun _ => by simp, fun _ _ hlt => by simp at hlt⟩

theorem dualFinsuppOfMatrix_support_chain {K' : Type*} [Field K'] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det)
    (p : Fin n → ℚ) (hp : Antitone p) :
    ∀ X ∈ (dualFinsuppOfMatrix V hV p hp).support,
    ∀ Y ∈ (dualFinsuppOfMatrix V hV p hp).support, X ≤ Y ∨ Y ≤ X :=
  dualFinsuppOfRep_support_chain _

theorem dualFinsuppOfMatrix_nonneg {K' : Type*} [Field K'] {n : ℕ}
    (V : Matrix (Fin n) (Fin n) K') (hV : IsUnit V.det)
    {p : Fin n → ℚ} (hp : Antitone p) (hp0 : ∀ i, 0 ≤ p i) (X : Submodule K' (Fin n → K')) :
    0 ≤ dualFinsuppOfMatrix V hV p hp X :=
  dualFinsuppOfRep_nonneg (fun i => by dsimp only; exact_mod_cast hp0 i) X

variable {K : Type} [Field K] [DecidableEq K]

/-- Sort `(U, p)` into nonincreasing order of `p : Fin n → ℚ` using `mergeSortDescQ`
(`0` field ops, `≤ n * Nat.clog 2 n` rational comparisons). -/
def sortBasisPairProg {n : ℕ} (U : Matrix (Fin n) (Fin n) K) (p : Fin n → ℚ) :
    AlgRAM K (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) := do
  let pairs := (List.finRange n).map fun j => (p j, j)
  let sorted ← mergeSortDescQ pairs
  let idx : Fin n → Fin n := fun i =>
    match sorted[i.val]? with
    | some (_, j) => j
    | none => i
  let p' : Fin n → ℚ := fun i => p (idx i)
  let U' : Matrix (Fin n) (Fin n) K := Matrix.of fun r i => U r (idx i)
  pure (U', p')

theorem sortBasisPairProg_spec {n : ℕ} {U : Matrix (Fin n) (Fin n) K} (hU : IsUnit U.det)
    (p : Fin n → ℚ) :
    let out := evalRAM (sortBasisPairProg U p)
    ∃ π : Equiv.Perm (Fin n),
      IsUnit out.1.det ∧
      Antitone out.2 ∧
      (∀ i, out.2 i = p (π i)) ∧
      (∀ r i, out.1 r i = U r (π i)) ∧
      ∀ (hU' : IsUnit out.1.det) (hp' : Antitone out.2),
        buildingPointOfMatrix out.1 hU' out.2 hp' =
          apartmentMap (basisOfMatrix U hU) (WithLp.toLp 2 fun j => (p j : ℝ)) := by
  dsimp only
  unfold sortBasisPairProg
  simp only [evalRAM_bind, evalRAM_pure]
  set pairs := (List.finRange n).map fun j => (p j, j)
  set sorted := evalRAM (mergeSortDescQ (K := K) pairs)
  have hperm : sorted.Perm pairs := mergeSortDescQ_perm pairs
  have hlen : sorted.length = n := by rw [hperm.length_eq]; simp [pairs]
  have hpairs_pw : sorted.Pairwise (fun a b => b.1 ≤ a.1) := mergeSortDescQ_pairwise pairs
  have hsnd_perm : (sorted.map Prod.snd).Perm (List.finRange n) := by
    have h1 := hperm.map Prod.snd
    have h2 : pairs.map Prod.snd = List.finRange n := by simp [pairs, Function.comp_def]
    rwa [h2] at h1
  have hfst : ∀ x ∈ sorted, x.1 = p x.2 := fun x hx => by
    have hx' := hperm.subset hx
    simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hx'
    obtain ⟨j, rfl⟩ := hx'
    rfl
  let idx : Fin n → Fin n := fun i =>
    match sorted[i.val]? with
    | some (_, j) => j
    | none => i
  have hidx_eq : ∀ i : Fin n, idx i = (sorted[i.val]'(by omega)).2 := fun i => by
    simp [idx, hlen]
  have hidx_fst : ∀ i : Fin n, (sorted[i.val]'(by omega)).1 = p (idx i) := fun i => by
    rw [hidx_eq i]
    exact hfst _ (List.getElem_mem _)
  have hidx_inj : Function.Injective idx := by
    have hnd : (sorted.map Prod.snd).Nodup := hsnd_perm.nodup_iff.mpr (List.nodup_finRange n)
    intro i₁ i₂ heq
    rw [hidx_eq i₁, hidx_eq i₂] at heq
    have hget1 : (sorted.map Prod.snd)[i₁.val]'(by simp [hlen]) =
        (sorted[i₁.val]'(by omega)).2 := by simp
    have hget2 : (sorted.map Prod.snd)[i₂.val]'(by simp [hlen]) =
        (sorted[i₂.val]'(by omega)).2 := by simp
    have heq' : (sorted.map Prod.snd)[i₁.val]'(by simp [hlen]) =
        (sorted.map Prod.snd)[i₂.val]'(by simp [hlen]) := by rw [hget1, hget2, heq]
    have hval := (List.Nodup.getElem_inj_iff hnd).mp heq'
    exact Fin.ext hval
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective idx ((Finite.injective_iff_bijective).mp hidx_inj)
  have hπ_apply : ∀ i, π i = idx i := fun _ => rfl
  have hanti : Antitone (fun i : Fin n => p (idx i)) := by
    intro i₁ i₂ hle
    dsimp only
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · rw [← hidx_fst i₁, ← hidx_fst i₂]
      exact (List.pairwise_iff_getElem.mp hpairs_pw) i₁.val i₂.val (by omega) (by omega) hlt
  have hU'_eq : (Matrix.of fun r i => U r (idx i)) = U.submatrix id π := by
    ext r i; simp [hπ_apply]
  have hU'_det : IsUnit (Matrix.of fun r i => U r (idx i)).det := by
    rw [hU'_eq, Matrix.det_permute' π U]
    have hsign : IsUnit (((Equiv.Perm.sign π : ℤ) : K)) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    exact hsign.mul hU
  refine ⟨π, hU'_det, hanti, fun i => rfl, fun r i => rfl, fun hU' hp' => ?_⟩
  have hantiR : Antitone (fun i : Fin n =>
      (WithLp.toLp 2 fun j : Fin n => (p j : ℝ) : EuclideanSpace ℝ (Fin n)) (π i)) :=
    fun _ _ hij => Rat.cast_mono (hanti hij)
  let U' : Matrix (Fin n) (Fin n) K := Matrix.of fun r i => U r (idx i)
  have h1 : buildingPointOfMatrix U' hU' (fun i => p (idx i)) hp' =
      mk ⟨fun i => (p (idx i) : ℝ), antitone_ratCast hp',
        CompleteFlag.ofBasis (basisOfMatrix U' hU')⟩ :=
    ofPair_eq _ _ _
  have h2 : apartmentMap (basisOfMatrix U hU) (WithLp.toLp 2 fun j => (p j : ℝ)) =
      mk ⟨fun i => (WithLp.toLp 2 fun j : Fin n => (p j : ℝ) : EuclideanSpace ℝ (Fin n)) (π i),
        hantiR, CompleteFlag.ofBasis ((basisOfMatrix U hU).reindex π.symm)⟩ :=
    (apartmentMap_eq_of_antitone (basisOfMatrix U hU) _ hantiR).trans (ofPair_eq _ _ _)
  change buildingPointOfMatrix U' hU' (fun i => p (idx i)) hp' = _
  rw [h1, h2]
  apply mk_eq_mk_of_rel
  refine ⟨funext fun i => by simp [hπ_apply], fun i _ _ => ?_⟩
  simp only [CompleteFlag.ofBasis_subspace, Module.Basis.flag]
  congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Module.Basis.reindex_apply, Equiv.symm_symm]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, funext fun r => by simp [U', hπ_apply]⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, funext fun r => by simp [U', hπ_apply]⟩

@[simp] theorem fieldOps_sortBasisPairProg {n : ℕ} (U : Matrix (Fin n) (Fin n) K) (p : Fin n → ℚ) :
    fieldOps (sortBasisPairProg U p) = 0 := by
  unfold sortBasisPairProg
  simp

theorem ratOps_sortBasisPairProg_le {n : ℕ} (U : Matrix (Fin n) (Fin n) K) (p : Fin n → ℚ) :
    ratOps (sortBasisPairProg U p) ≤ n * Nat.clog 2 n := by
  unfold sortBasisPairProg
  simp only [ratOps_bind, ratOps_pure, add_zero]
  simpa using ratOps_mergeSortDescQ_le (K := K) ((List.finRange n).map fun j => (p j, j))

/-! ### Lemma 3.4 (`lem:recover`): executable `O(m n³)` zero-penalty recovery -/

/-- One subspace pass of Lemma 3.4 (`lem:recover`, `main.tex:821-831`):
computes an adapted basis `(U, js)` for `S_mat`, tests `α = c_k - ∑_{j ∈ js} p_j > 0`, and if
positive increments `p_{j_1}` by `α` and re-sorts `(U, p)`. -/
private def recoverOneStepProg {n d : ℕ} (S_mat : Matrix (Fin n) (Fin d) K) (ck : ℚ)
    (state : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) :
    AlgRAM K (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) := do
  let Ujs ← adaptedBasisProg state.1 S_mat
  let js := Ujs.2.take n
  let sumP ← foldlRAM (fun s j => doAddQ s (state.2 j)) (0 : ℚ) js
  let α ← doSubQ ck sumP
  let nonpos ← doLeQ α (0 : ℚ)
  if !nonpos then
    match js with
    | [] => pure state
    | j₁ :: _ => do
      let newVal ← doAddQ (state.2 j₁) α
      let pRaw : Fin n → ℚ := fun j => if j = j₁ then newVal else state.2 j
      sortBasisPairProg Ujs.1 pRaw
  else
    pure state

/-- **Executable `O(m n³)` algorithm for Lemma 3.4 (`lem:recover`, `main.tex:804-835`)**:
given basis matrices `S_mat k` of subspaces `S_k` (`k ∈ Fin m`), weights `c : Fin m → ℚ`, and a
point `(V, p)` in `[0, c_max K^n]`, eliminates all positive penalties `c_k + b_{S_k} > 0` without
increasing `∑ p_i + ∑ max(0, c_k + b_{S_k})`. -/
def recoverZeroPenaltyProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K) (c : Fin m → ℚ)
    (V : Matrix (Fin n) (Fin n) K) (p : Fin n → ℚ) :
    AlgRAM K (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) :=
  foldlRAM (fun st k => recoverOneStepProg (S_mat k) (c k) st) (V, p) (List.finRange m)

/-- Helper: folding `doAddQ` over a list `js` sums `p j` over `j ∈ js`. -/
theorem evalRAM_sumListQ {n : ℕ} (p : Fin n → ℚ) (js : List (Fin n)) (init : ℚ) :
    evalRAM (K := K) (foldlRAM (fun s j => doAddQ s (p j)) init js) =
      init + (js.map p).sum := by
  rw [evalRAM_foldlRAM]
  have h1 : ∀ (xs : List (Fin n)) (a : ℚ),
      xs.foldl (fun acc x => acc + p x) a = a + (xs.map p).sum := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons j xs ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (a + p j), add_assoc]
  simpa only [evalRAM_doAddQ] using h1 js init

/-- **Lemma 3.4 (Correctness)** (`lem:recover`, `eqn:modify`, `main.tex:804-835`):
assuming each `S_mat k` has `1 ≤ d k` linearly independent columns spanning `S k`, `c k ≤ c_max`,
`V` is invertible, and `p` is antitone with `0 ≤ p i ≤ c_max`, `recoverZeroPenaltyProg` returns an
invertible `V'` and antitone `p'` in `[0, c_max]` with zero penalty (`c_k + b_{S_k}(q, Y) ≤ 0` for
all `k`) and `∑ q_i ≤ ∑ p_i + ∑_k max(0, c_k + b_{S_k}(p, X))`. -/
theorem recoverZeroPenaltyProg_spec {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hd_pos : ∀ k, 1 ≤ d k)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c : Fin m → ℚ) {c_max : ℚ} (hc_le : ∀ k, c k ≤ c_max)
    {V : Matrix (Fin n) (Fin n) K} (hV : IsUnit V.det)
    {p : Fin n → ℚ} (hp_anti : Antitone p) (hp_box : ∀ i, 0 ≤ p i ∧ p i ≤ c_max) :
    let S : Fin m → Submodule K (Fin n → K) := fun k =>
      Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
    let out := evalRAM (recoverZeroPenaltyProg S_mat c V p)
    ∃ (hV' : IsUnit out.1.det) (hp' : Antitone out.2),
      let x₀ := buildingPointOfMatrix V hV p hp_anti
      let x' := buildingPointOfMatrix out.1 hV' out.2 hp'
      (∀ i, 0 ≤ out.2 i ∧ out.2 i ≤ c_max) ∧
      (∀ k : Fin m, (c k : ℝ) + busemannSubspace (S k) x' ≤ 0) ∧
      busemannNegTop K n x' ≤
        busemannNegTop K n x₀ + ∑ k : Fin m, max 0 ((c k : ℝ) + busemannSubspace (S k) x₀) := by
  dsimp only
  set S : Fin m → Submodule K (Fin n → K) := fun k =>
    Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
  have hstep : ∀ (k : Fin m) (Vk : Matrix (Fin n) (Fin n) K) (hVk : IsUnit Vk.det)
      (pk : Fin n → ℚ) (hpk : Antitone pk) (hbox : ∀ i, 0 ≤ pk i ∧ pk i ≤ c_max),
      let res := evalRAM (recoverOneStepProg (S_mat k) (c k) (Vk, pk))
      ∃ (hVk' : IsUnit res.1.det) (hpk' : Antitone res.2),
        let x := buildingPointOfMatrix Vk hVk pk hpk
        let x' := buildingPointOfMatrix res.1 hVk' res.2 hpk'
        (∀ i, 0 ≤ res.2 i ∧ res.2 i ≤ c_max) ∧
        (∀ l : Fin m, busemannSubspace (S l) x' ≤ busemannSubspace (S l) x) ∧
        ((c k : ℝ) + busemannSubspace (S k) x' ≤ 0) ∧
        (busemannNegTop K n x' + ∑ l : Fin m, max 0 ((c l : ℝ) + busemannSubspace (S l) x') ≤
          busemannNegTop K n x + ∑ l : Fin m, max 0 ((c l : ℝ) + busemannSubspace (S l) x)) := by
    intro k Vk hVk pk hpk hbox
    dsimp only
    obtain ⟨hU_det, hjs_len, hjs_pw, hflag, hS_span⟩ := adaptedBasisProg_spec hVk (hS_li k)
    set U := (evalRAM (adaptedBasisProg Vk (S_mat k))).1
    set js := (evalRAM (adaptedBasisProg Vk (S_mat k))).2
    have hdk_le : d k ≤ n := by
      have hcard := (hS_li k).fintype_card_le_finrank
      simpa [Fintype.card_fin, Module.finrank_pi] using hcard
    have htake_eq : js.take n = js := List.take_of_length_le (by omega)
    have hjs_nd : js.Nodup := hjs_pw.imp (fun h => ne_of_lt h)
    let J : Finset (Fin n) := js.toFinset
    have hS_J : S k = Submodule.span K (basisOfMatrix U hU_det '' (J : Set (Fin n))) := by
      dsimp only [S]
      rw [← hS_span]
      congr 1; ext v
      simp [J, basisOfMatrix]
    have hflag_eq : CompleteFlag.ofBasis (basisOfMatrix U hU_det) =
        CompleteFlag.ofBasis (basisOfMatrix Vk hVk) := by
      apply CompleteFlag.ext; funext i
      simp only [CompleteFlag.ofBasis_subspace, Module.Basis.flag]
      have h1 := hflag i
      simpa [basisOfMatrix] using h1
    set x := buildingPointOfMatrix Vk hVk pk hpk
    have hx_U : x = apartmentMap (basisOfMatrix U hU_det) (WithLp.toLp 2 fun j => (pk j : ℝ)) := by
      have h1 : x = buildingPointOfMatrix U hU_det pk hpk := by
        dsimp only [x]
        unfold buildingPointOfMatrix
        rw [hflag_eq]
      rw [h1, buildingPointOfMatrix_eq_apartmentMap]
    have hsum_eq : ((js.map pk).sum : ℝ) = subspacePairing (S k) x := by
      rw [hx_U, subspacePairing_apartmentMap_of_span_eq hS_J]
      have h1 : (js.map pk).sum = ∑ j ∈ J, pk j := by
        rw [← List.sum_toFinset _ hjs_nd]
      rw [h1, Rat.cast_sum]
    have hbus_k : (c k : ℝ) + busemannSubspace (S k) x = ((c k - (js.map pk).sum : ℚ) : ℝ) := by
      rw [busemannSubspace_eq, ← hsum_eq, Rat.cast_sub]
      ring
    set α : ℚ := c k - (js.map pk).sum
    have hstep_eval : evalRAM (recoverOneStepProg (S_mat k) (c k) (Vk, pk)) =
        if !decide (α ≤ 0) then
          match js.head? with
          | none => (Vk, pk)
          | some j₁ =>
            evalRAM (sortBasisPairProg U (fun j => if j = j₁ then pk j₁ + α else pk j))
        else (Vk, pk) := by
      unfold recoverOneStepProg
      simp only [evalRAM_bind, evalRAM_sumListQ, zero_add, evalRAM_doSubQ, evalRAM_doLeQ]
      change evalRAM (if !decide (c k - ((js.take n).map pk).sum ≤ 0) then
        match js.take n with
        | [] => pure (Vk, pk)
        | j₁ :: _ => do
          let newVal ← doAddQ (pk j₁) (c k - ((js.take n).map pk).sum)
          sortBasisPairProg U fun j => if j = j₁ then newVal else pk j
        else pure (Vk, pk)) = _
      rw [htake_eq]
      change evalRAM (if !decide (α ≤ 0) then
        match js with
        | [] => pure (Vk, pk)
        | j₁ :: _ => do
          let newVal ← doAddQ (pk j₁) α
          sortBasisPairProg U fun j => if j = j₁ then newVal else pk j
        else pure (Vk, pk)) = _
      split_ifs
      · exact (show ∀ xs : List (Fin n),
          evalRAM (K := K) (match xs with
            | [] => pure (Vk, pk)
            | j₁ :: _ => do
              let newVal ← doAddQ (pk j₁) α
              sortBasisPairProg U fun j => if j = j₁ then newVal else pk j) =
          match xs.head? with
          | none => (Vk, pk)
          | some j₁ =>
            evalRAM (sortBasisPairProg U (fun j => if j = j₁ then pk j₁ + α else pk j)) from
          fun xs => by cases xs <;> simp) js
      · simp
    by_cases hle0 : α ≤ 0
    · have hstep0 : evalRAM (recoverOneStepProg (S_mat k) (c k) (Vk, pk)) = (Vk, pk) := by
        rw [hstep_eval]; simp [hle0]
      rw [hstep0]
      refine ⟨hVk, hpk, hbox, fun _ => le_rfl, ?_, le_rfl⟩
      rw [hbus_k]
      exact_mod_cast hle0
    · have hpos : (0 : ℚ) < α := lt_of_not_ge hle0
      obtain ⟨j₁, rest, hjs_eq⟩ : ∃ j₁ rest, js = j₁ :: rest := by
        cases h : js with
        | nil => have : (0 : ℕ) = d k := by simpa [h] using hjs_len
                 have := hd_pos k; omega
        | cons a b => exact ⟨a, b, rfl⟩
      let pRaw : Fin n → ℚ := fun j => if j = j₁ then pk j₁ + α else pk j
      have hstep1 : evalRAM (recoverOneStepProg (S_mat k) (c k) (Vk, pk)) =
          evalRAM (sortBasisPairProg U pRaw) := by
        rw [hstep_eval]; simp [hle0, hjs_eq, pRaw]
      rw [hstep1]
      obtain ⟨π, hU'_det, hp'_anti, hp'_eq, _, hpt_eq⟩ := sortBasisPairProg_spec hU_det pRaw
      refine ⟨hU'_det, hp'_anti, ?_, ?_, ?_, ?_⟩
      · have hraw_box : ∀ j : Fin n, 0 ≤ pRaw j ∧ pRaw j ≤ c_max := by
          intro j
          dsimp only [pRaw]
          split_ifs with hj
          · subst hj
            have hrest_nn : (0 : ℚ) ≤ (rest.map pk).sum :=
              List.sum_nonneg (by
                intro q hq; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq; exact (hbox r).1)
            have hval : pk j + α = c k - (rest.map pk).sum := by
              simp only [α, hjs_eq, List.map_cons, List.sum_cons]; ring
            constructor
            · linarith [(hbox j).1, hpos]
            · linarith [hc_le k, hrest_nn]
          · exact hbox j
        intro i
        rw [hp'_eq i]
        exact hraw_box (π i)
      · intro l
        rw [hpt_eq hU'_det hp'_anti, hx_U, busemannSubspace_eq, busemannSubspace_eq]
        have hmono : subspacePairing (S l)
            (apartmentMap (basisOfMatrix U hU_det) (WithLp.toLp 2 fun j => (pk j : ℝ))) ≤
            subspacePairing (S l)
            (apartmentMap (basisOfMatrix U hU_det) (WithLp.toLp 2 fun j => (pRaw j : ℝ))) := by
          refine subspacePairing_apartmentMap_mono (basisOfMatrix U hU_det) (S l) fun j => ?_
          dsimp only [WithLp.ofLp_toLp, pRaw]
          split_ifs with hj
          · subst hj; rw [Rat.cast_add]; linarith [show (0 : ℝ) < (α : ℝ) by exact_mod_cast hpos]
          · exact le_rfl
        linarith
      · rw [hpt_eq hU'_det hp'_anti, busemannSubspace_eq,
          subspacePairing_apartmentMap_of_span_eq hS_J]
        have hj₁_mem : j₁ ∈ J := by simp [J, hjs_eq]
        have hsum_raw : ∑ j ∈ J, (pRaw j : ℝ) = (∑ j ∈ J, (pk j : ℝ)) + (α : ℝ) := by
          have h1 : ∀ j ∈ J, (pRaw j : ℝ) = (pk j : ℝ) + if j = j₁ then (α : ℝ) else 0 := by
            intro j _; dsimp only [pRaw]; split_ifs with hj <;> simp [hj]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [hj₁_mem]
        rw [hsum_raw, ← Rat.cast_sum]
        have h1 : (∑ j ∈ J, pk j) = (js.map pk).sum := List.sum_toFinset pk hjs_nd
        rw [h1]
        have : (α : ℝ) = (c k : ℝ) - ((js.map pk).sum : ℝ) := by simp [α]
        linarith
      · have hneg_inc : busemannNegTop K n
            (buildingPointOfMatrix (evalRAM (sortBasisPairProg U pRaw)).1 hU'_det
              (evalRAM (sortBasisPairProg U pRaw)).2 hp'_anti) =
            busemannNegTop K n x + (α : ℝ) := by
          rw [busemannNegTop_eq, busemannNegTop_eq]
          have h1 : ∑ i : Fin n,
              (buildingPointOfMatrix (evalRAM (sortBasisPairProg U pRaw)).1 hU'_det
                (evalRAM (sortBasisPairProg U pRaw)).2 hp'_anti).vec i =
              ∑ j : Fin n, (pRaw j : ℝ) := by
            calc ∑ i : Fin n,
                  (buildingPointOfMatrix (evalRAM (sortBasisPairProg U pRaw)).1 hU'_det
                    (evalRAM (sortBasisPairProg U pRaw)).2 hp'_anti).vec i
                = ∑ i : Fin n, (pRaw (π i) : ℝ) :=
                  Finset.sum_congr rfl fun i _ => by rw [vec_buildingPointOfMatrix, hp'_eq i]
              _ = ∑ j : Fin n, (pRaw j : ℝ) := Equiv.sum_comp π (fun j => (pRaw j : ℝ))
          have h2 : ∑ i : Fin n, x.vec i = ∑ j : Fin n, (pk j : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => vec_buildingPointOfMatrix Vk hVk pk hpk i
          rw [h1, h2]
          have h3 : ∀ j : Fin n,
              (pRaw j : ℝ) = (pk j : ℝ) + if j = j₁ then (α : ℝ) else 0 := by
            intro j; dsimp only [pRaw]; split_ifs with hj <;> simp [hj]
          simp_rw [h3]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        have hpen_drop :
            ∑ l : Fin m, max 0 ((c l : ℝ) + busemannSubspace (S l)
              (buildingPointOfMatrix (evalRAM (sortBasisPairProg U pRaw)).1 hU'_det
                (evalRAM (sortBasisPairProg U pRaw)).2 hp'_anti)) ≤
            (∑ l : Fin m, max 0 ((c l : ℝ) + busemannSubspace (S l) x)) - (α : ℝ) := by
          have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hpos
          have hle_each : ∀ l : Fin m,
              max 0 ((c l : ℝ) + busemannSubspace (S l)
                (buildingPointOfMatrix (evalRAM (sortBasisPairProg U pRaw)).1 hU'_det
                  (evalRAM (sortBasisPairProg U pRaw)).2 hp'_anti)) ≤
              max 0 ((c l : ℝ) + busemannSubspace (S l) x) -
                if l = k then (α : ℝ) else 0 := by
            intro l
            by_cases hlk : l = k
            · subst hlk
              simp only [↓reduceIte]
              have hzero : max 0 ((c l : ℝ) + busemannSubspace (S l)
                  (buildingPointOfMatrix (evalRAM (sortBasisPairProg U pRaw)).1 hU'_det
                    (evalRAM (sortBasisPairProg U pRaw)).2 hp'_anti)) = 0 := by
                rw [max_eq_left]
                rw [hpt_eq hU'_det hp'_anti, busemannSubspace_eq,
                  subspacePairing_apartmentMap_of_span_eq hS_J]
                have hj₁_mem : j₁ ∈ J := by simp [J, hjs_eq]
                have hsum_raw : ∑ j ∈ J, (pRaw j : ℝ) = (∑ j ∈ J, (pk j : ℝ)) + (α : ℝ) := by
                  have h1 : ∀ j ∈ J, (pRaw j : ℝ) =
                      (pk j : ℝ) + if j = j₁ then (α : ℝ) else 0 := by
                    intro j _; dsimp only [pRaw]; split_ifs with hj <;> simp [hj]
                  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
                  simp [hj₁_mem]
                rw [hsum_raw, ← Rat.cast_sum]
                have h1 : (∑ j ∈ J, pk j) = (js.map pk).sum := List.sum_toFinset pk hjs_nd
                rw [h1]
                have : (α : ℝ) = (c l : ℝ) - ((js.map pk).sum : ℝ) := by simp [α]
                linarith
              rw [hzero, hbus_k, max_eq_right hαR.le, sub_self]
            · simp only [hlk, ↓reduceIte, sub_zero]
              refine max_le_max_left 0 ?_
              rw [hpt_eq hU'_det hp'_anti, hx_U, busemannSubspace_eq, busemannSubspace_eq]
              have hmono : subspacePairing (S l)
                  (apartmentMap (basisOfMatrix U hU_det) (WithLp.toLp 2 fun j => (pk j : ℝ))) ≤
                  subspacePairing (S l)
                  (apartmentMap (basisOfMatrix U hU_det) (WithLp.toLp 2 fun j => (pRaw j : ℝ))) :=
                subspacePairing_apartmentMap_mono (basisOfMatrix U hU_det) (S l) fun j => by
                  dsimp only [WithLp.ofLp_toLp, pRaw]
                  split_ifs with hj
                  · subst hj; rw [Rat.cast_add]; linarith
                  · exact le_rfl
              linarith
          calc ∑ l : Fin m, max 0 ((c l : ℝ) + busemannSubspace (S l)
                  (buildingPointOfMatrix (evalRAM (sortBasisPairProg U pRaw)).1 hU'_det
                    (evalRAM (sortBasisPairProg U pRaw)).2 hp'_anti))
              ≤ ∑ l : Fin m, (max 0 ((c l : ℝ) + busemannSubspace (S l) x) -
                  if l = k then (α : ℝ) else 0) :=
                Finset.sum_le_sum fun l _ => hle_each l
            _ = (∑ l : Fin m, max 0 ((c l : ℝ) + busemannSubspace (S l) x)) - (α : ℝ) := by
                rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
        linarith
  unfold recoverZeroPenaltyProg
  rw [evalRAM_foldlRAM]
  suffices ∀ (xs : List (Fin m)) (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ))
      (hVst : IsUnit st.1.det) (hpst : Antitone st.2) (hbox : ∀ i, 0 ≤ st.2 i ∧ st.2 i ≤ c_max),
      let res := xs.foldl (fun a k => evalRAM (recoverOneStepProg (S_mat k) (c k) a)) st
      ∃ (hVr : IsUnit res.1.det) (hpr : Antitone res.2),
        let x₀ := buildingPointOfMatrix st.1 hVst st.2 hpst
        let x' := buildingPointOfMatrix res.1 hVr res.2 hpr
        (∀ i, 0 ≤ res.2 i ∧ res.2 i ≤ c_max) ∧
        (∀ l : Fin m, busemannSubspace (S l) x' ≤ busemannSubspace (S l) x₀) ∧
        (∀ k ∈ xs, (c k : ℝ) + busemannSubspace (S k) x' ≤ 0) ∧
        (busemannNegTop K n x' + ∑ l : Fin m, max 0 ((c l : ℝ) + busemannSubspace (S l) x') ≤
          busemannNegTop K n x₀ + ∑ l : Fin m, max 0 ((c l : ℝ) + busemannSubspace (S l) x₀)) by
    obtain ⟨hV', hp', hbox', _, hzero', hobj'⟩ :=
      this (List.finRange m) (V, p) hV hp_anti hp_box
    refine ⟨hV', hp', hbox', fun k => hzero' k (List.mem_finRange k), ?_⟩
    have hpen0 : ∑ l : Fin m,
        max 0 ((c l : ℝ) + busemannSubspace (S l) (buildingPointOfMatrix _ hV' _ hp')) = 0 :=
      Finset.sum_eq_zero fun l _ => max_eq_left (hzero' l (List.mem_finRange l))
    linarith
  intro xs
  induction xs with
  | nil =>
    intro st hVst hpst hbox
    exact ⟨hVst, hpst, hbox, fun _ => le_rfl, fun _ h => by simp at h, le_rfl⟩
  | cons k xs ih =>
    intro st hVst hpst hbox
    simp only [List.foldl_cons]
    obtain ⟨hV1, hp1, hbox1, hmono1, hzero1, hobj1⟩ := hstep k st.1 hVst st.2 hpst hbox
    obtain ⟨hV2, hp2, hbox2, hmono2, hzero2, hobj2⟩ := ih _ hV1 hp1 hbox1
    refine ⟨hV2, hp2, hbox2, fun l => (hmono2 l).trans (hmono1 l), fun l hl => ?_,
      hobj2.trans hobj1⟩
    rw [List.mem_cons] at hl
    rcases hl with rfl | hl
    · linarith [hmono2 l, hzero1]
    · exact hzero2 l hl

/-- **Lemma 3.4 (Field-operation complexity)**: `recoverZeroPenaltyProg` executes at most
`14 * m * n³` field operations in `K`. -/
theorem fieldOps_recoverZeroPenaltyProg_le {n m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, d k ≤ n)
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K) (c : Fin m → ℚ)
    (V : Matrix (Fin n) (Fin n) K) (p : Fin n → ℚ) :
    fieldOps (recoverZeroPenaltyProg S_mat c V p) ≤ 14 * m * n ^ 3 := by
  unfold recoverZeroPenaltyProg
  have h1 := fieldOps_foldlRAM_le (K := K) (B := 14 * n ^ 3)
    (fun st k => recoverOneStepProg (S_mat k) (c k) st)
    (fun st k => by
      unfold recoverOneStepProg
      simp only [fieldOps_bind, fieldOps_doSubQ, fieldOps_doLeQ]
      have ha := fieldOps_adaptedBasisProg_le (hd k) st.1 (S_mat k)
      have hs : fieldOps (foldlRAM (fun s j => doAddQ (K := K) s (st.2 j)) 0
          ((evalRAM (adaptedBasisProg st.1 (S_mat k))).2.take n)) = 0 :=
        Nat.eq_zero_of_le_zero <| by
          simpa using fieldOps_foldlRAM_le (K := K) (B := 0)
            (fun s j => doAddQ (K := K) s (st.2 j)) (fun _ _ => by simp) 0
            ((evalRAM (adaptedBasisProg st.1 (S_mat k))).2.take n)
      rw [hs]
      split_ifs
      · cases (evalRAM (adaptedBasisProg st.1 (S_mat k))).2.take n with
        | nil => simp; omega
        | cons j₁ rest =>
          simp only [fieldOps_bind, fieldOps_doAddQ, fieldOps_sortBasisPairProg]
          omega
      · simp; omega) (V, p) (List.finRange m)
  refine h1.trans ?_
  simp only [List.length_finRange]
  have : m * (14 * n ^ 3) = 14 * m * n ^ 3 := by ring
  omega

/-- **Lemma 3.4 (Rational-operation complexity)**: `recoverZeroPenaltyProg` executes at most
`m * (n * Nat.clog 2 n + n + 3)` rational operations. -/
theorem ratOps_recoverZeroPenaltyProg_le {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K) (c : Fin m → ℚ)
    (V : Matrix (Fin n) (Fin n) K) (p : Fin n → ℚ) :
    ratOps (recoverZeroPenaltyProg S_mat c V p) ≤ m * (n * Nat.clog 2 n + n + 3) := by
  unfold recoverZeroPenaltyProg
  have h1 := ratOps_foldlRAM_le (K := K) (B := n * Nat.clog 2 n + n + 3)
    (fun st k => recoverOneStepProg (S_mat k) (c k) st)
    (fun st k => by
      unfold recoverOneStepProg
      simp only [ratOps_bind, ratOps_adaptedBasisProg, ratOps_doSubQ, ratOps_doLeQ, zero_add]
      set js := (evalRAM (adaptedBasisProg st.1 (S_mat k))).2.take n
      have hlen : js.length ≤ n := by simp [js]
      have hs := ratOps_foldlRAM_le (K := K) (B := 1)
        (fun s j => doAddQ (K := K) s (st.2 j)) (fun _ _ => by simp) 0 js
      rw [mul_one] at hs
      split_ifs
      · cases hjs : js with
        | nil => rw [hjs, List.length_nil] at hs; simp only [ratOps_pure]; omega
        | cons j₁ rest =>
          simp only [ratOps_bind, ratOps_doAddQ]
          have hsort := ratOps_sortBasisPairProg_le (K := K)
            (evalRAM (adaptedBasisProg st.1 (S_mat k))).1
            (fun j : Fin n => if j = j₁ then evalRAM (K := K) (doAddQ (st.2 j₁)
              (evalRAM (K := K) (doSubQ (c k)
                (evalRAM (K := K) (foldlRAM (fun s j => doAddQ s (st.2 j)) 0 (j₁ :: rest))))))
              else st.2 j)
          rw [hjs] at hs hlen
          omega
      · simp only [ratOps_pure]; omega) (V, p) (List.finRange m)
  simpa only [List.length_finRange] using h1

end RecoverAlgorithm

end Papers.arxiv_2608_13972
