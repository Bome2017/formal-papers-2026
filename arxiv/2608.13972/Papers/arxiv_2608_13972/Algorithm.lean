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

public import Papers.arxiv_2608_13972.Recover
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incremental Busemann Subgradient Method: Definitions and Complexity Bounds

Formalizes the Busemann subgradient formulas (`eqn:subgradient`, `main.tex:838-855`), the
executable algebraic RAM implementation of the incremental Busemann subgradient method (Steps 0–3,
`main.tex:877-905`), the common-denominator bit-length machinery, and the per-iteration field and
rational operation bounds (**Theorem 3.5**, `thm:main_cu`, `main.tex:906-916`) of Hiroshi Hirai,
*Horospherically convex optimization for fractional subspace packing and its applications*
(`arXiv:2608.13972`).

## Main definitions

* `Papers.arxiv_2608_13972.busemannComponent`: summands `f_0, f_1, …, f_m` (`main.tex:839-841`).
* `Papers.arxiv_2608_13972.evalBusemannObjProg`: executable exact rational evaluation of
  `busemannObj` at a basis-vector pair `(V, p)`.
* `Papers.arxiv_2608_13972.incrementalBusemannProg`: executable incremental Busemann subgradient
  method returning `(V_best, p_best, val_best)` over `N` outer iterations.
* `Papers.arxiv_2608_13972.subgradIters`: iteration count `O(c_max² n² m² ε⁻²)`.
* `Papers.arxiv_2608_13972.commonDenom`: common denominator of all iterate coordinates.

## Main results

* `Papers.arxiv_2608_13972.isBusemannSubgradient_busemannComponent_pos` and
  `Papers.arxiv_2608_13972.isBusemannSubgradient_busemannComponent_nonpos`: exact subgradients.
* `Papers.arxiv_2608_13972.fieldOps_incrementalBusemannProg_le`: `≤ N * (28 * m * n³)`.
* `Papers.arxiv_2608_13972.ratOps_incrementalBusemannProg_le`:
  `≤ 3 * m + N * (m * (n * ⌈log₂ n⌉ + 4 * n + 7) + 3 * n + 4)`.
* `Papers.arxiv_2608_13972.bitLength_commonDenom_le`: polynomial bit-length of `commonDenom`.
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix EuclideanBuilding

section BusemannSubgradients

variable {K : Type*} [Field K] {n m : ℕ}

/-- The `m + 1` horospherically convex summands `f_0 = b_{-K^n}` and
`f_k(x) = u_k max(0, c_k + b_{S_k}(x))` (`k = 1, …, m`) (`main.tex:839-841`). -/
@[expose]
noncomputable def busemannComponent (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (k : Fin (m + 1)) (x : EuclideanBuilding K n) : ℝ :=
  Fin.cases (busemannNegTop K n x)
    (fun k' => u k' * max 0 (c k' + busemannSubspace (S k') x)) k

theorem busemannComponent_zero (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (x : EuclideanBuilding K n) :
    busemannComponent S c u 0 x = busemannNegTop K n x := rfl

theorem busemannComponent_succ (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (k' : Fin m) (x : EuclideanBuilding K n) :
    busemannComponent S c u k'.succ x = u k' * max 0 (c k' + busemannSubspace (S k') x) := rfl

theorem sum_busemannComponent (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (x : EuclideanBuilding K n) :
    ∑ k : Fin (m + 1), busemannComponent S c u k x = busemannObj S c u x := by
  rw [Fin.sum_univ_succ, busemannObj_eq_add]
  rfl

/-- Busemann subgradient of `f_k` (`k ≥ 1`) when `c_k + b_{S_k}(x) ≥ 0` (`eqn:subgradient`). -/
theorem isBusemannSubgradient_busemannComponent_pos (K_set : Set (EuclideanBuilding K n))
    {S : Submodule K (Fin n → K)} {b : Module.Basis (Fin n) K (Fin n → K)} {J : Finset (Fin n)}
    (hS : S = Submodule.span K (b '' (J : Set (Fin n))))
    (p : EuclideanSpace ℝ (Fin n)) {c u : ℝ} (hu : 0 ≤ u)
    (hpos : 0 ≤ c + busemannSubspace S (apartmentMap b p)) :
    IsBusemannSubgradient K_set (fun z => u * max 0 (c + busemannSubspace S z))
      (apartmentMap b p) ((apartmentRay b p (indicatorVec J)).scale hu) := by
  refine ⟨by simp, fun y _ => ?_⟩
  dsimp only
  have hb := busemannFn_apartmentRay_indicator hS p y
  rw [busemannFn_scale, max_eq_right hpos]
  have h1 : c + busemannSubspace S y ≤ max 0 (c + busemannSubspace S y) := le_max_right _ _
  have h2 : u * (c + busemannSubspace S y) ≤ u * max 0 (c + busemannSubspace S y) :=
    mul_le_mul_of_nonneg_left h1 hu
  have h3 : u * (c + busemannSubspace S y) =
      u * (c + busemannSubspace S (apartmentMap b p)) +
        u * busemannFn (apartmentRay b p (indicatorVec J)) y := by
    rw [hb]; ring
  linarith

/-- Busemann subgradient of `f_k` (`k ≥ 1`) when `c_k + b_{S_k}(x) ≤ 0` (`eqn:subgradient`). -/
theorem isBusemannSubgradient_busemannComponent_nonpos (K_set : Set (EuclideanBuilding K n))
    (S : Submodule K (Fin n → K)) (x : EuclideanBuilding K n) {c u : ℝ} (hu : 0 ≤ u)
    (hnonpos : c + busemannSubspace S x ≤ 0) :
    IsBusemannSubgradient K_set (fun z => u * max 0 (c + busemannSubspace S z))
      x (GeodesicRay.const x) := by
  refine ⟨GeodesicRay.const_apply x 0, fun y _ => ?_⟩
  dsimp only
  rw [busemannFn_const, max_eq_left hnonpos, mul_zero, add_zero]
  exact mul_nonneg hu (le_max_left 0 _)

/-- Speed bound `≤ √n` for the `k = 0` Busemann subgradient ray. -/
theorem speed_apartmentRay_negTop_le (b : Module.Basis (Fin n) K (Fin n → K))
    (p : EuclideanSpace ℝ (Fin n)) :
    (apartmentRay b p (-indicatorVec Finset.univ)).speed ≤ Real.sqrt (n : ℝ) := by
  rw [apartmentRay_speed, norm_neg, norm_indicatorVec]
  simp

/-- Speed bound `≤ √n` for a scaled subspace Busemann subgradient ray when `0 ≤ u ≤ 1`. -/
theorem speed_apartmentRay_indicator_scale_le (b : Module.Basis (Fin n) K (Fin n → K))
    (p : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((apartmentRay b p (indicatorVec J)).scale hu0).speed ≤ Real.sqrt (n : ℝ) := by
  rw [GeodesicRay.scale_speed, apartmentRay_speed, norm_indicatorVec]
  have hcard : (J.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ J).trans (by simp)
  have hsq : Real.sqrt (J.card : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hcard
  calc u * Real.sqrt (J.card : ℝ) ≤ 1 * Real.sqrt (J.card : ℝ) :=
        mul_le_mul_of_nonneg_right hu1 (Real.sqrt_nonneg _)
    _ = Real.sqrt (J.card : ℝ) := one_mul _
    _ ≤ Real.sqrt (n : ℝ) := hsq

private theorem mk_eq_apartmentMap_of_flag_basis (r : BuildingRep K n)
    {b : Module.Basis (Fin n) K (Fin n → K)} (hb : CompleteFlag.ofBasis b = r.flag) :
    mk r = apartmentMap b (WithLp.toLp 2 r.vec) := by
  have hanti : Antitone (fun i : Fin n =>
      (WithLp.toLp 2 r.vec : EuclideanSpace ℝ (Fin n)) (Equiv.refl _ i)) := r.antitone
  rw [apartmentMap_eq_of_antitone b (WithLp.toLp 2 r.vec) hanti, ofPair_eq]
  apply mk_eq_mk_of_rel
  refine ⟨rfl, fun i _ _ => ?_⟩
  rw [← hb]
  simp [CompleteFlag.ofBasis_subspace, Module.Basis.flag]

/-- Every summand `busemannComponent S c u k` admits a Busemann subgradient of speed `≤ √n` at
every point of `B(K^n)` whenever `0 ≤ u_k ≤ 1`. -/
theorem exists_busemannSubgradient_component (K_set : Set (EuclideanBuilding K n))
    (S : Fin m → Submodule K (Fin n → K)) (c u : Fin m → ℝ)
    (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k ≤ 1)
    (k : Fin (m + 1)) (z : EuclideanBuilding K n) :
    ∃ γ : GeodesicRay (EuclideanBuilding K n),
      IsBusemannSubgradient K_set (busemannComponent S c u k) z γ ∧
      γ.speed ≤ Real.sqrt (n : ℝ) := by
  cases k using Fin.cases with
  | zero =>
    have hf : busemannComponent S c u 0 = fun z => busemannNegTop K n z := by
      funext z; simp [busemannComponent]
    rw [hf]
    induction z using EuclideanBuilding.ind with
    | h rz =>
      obtain ⟨b, hb⟩ := rz.flag.exists_basis
      let pVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 rz.vec
      have hz_ap : mk rz = apartmentMap b pVec := mk_eq_apartmentMap_of_flag_basis rz hb
      rw [hz_ap]
      refine ⟨apartmentRay b pVec (-indicatorVec Finset.univ), ?_,
        speed_apartmentRay_negTop_le b pVec⟩
      have h := isBusemannSubgradient_busemannNegTop K_set b pVec zero_le_one
      have hscale : (apartmentRay b pVec (-indicatorVec Finset.univ)).scale zero_le_one =
          apartmentRay b pVec (-indicatorVec Finset.univ) := by
        ext t <;> simp
      rw [hscale] at h
      simpa using h
  | succ k' =>
    have hf : busemannComponent S c u k'.succ =
        fun z => u k' * max 0 (c k' + busemannSubspace (S k') z) := by
      funext z; simp [busemannComponent]
    rw [hf]
    by_cases hpos : 0 ≤ c k' + busemannSubspace (S k') z
    · induction z using EuclideanBuilding.ind with
      | h rz =>
        obtain ⟨Y, hY_S⟩ := CompleteFlag.exists_containing_subspace (S k')
        obtain ⟨b, σ, hX, hY⟩ := exists_common_apartment_basis_perm rz.flag Y
        set r := Module.finrank K (S k')
        have hr : r ≤ n := by simpa [Module.finrank_pi] using Submodule.finrank_le (S k')
        let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (σ i).val < r
        have hS_span : S k' = Submodule.span K (b '' (J : Set (Fin n))) := by
          rw [← hY_S, hY ⟨r, Nat.lt_succ_of_le hr⟩]
          congr 2; ext i; simp [J, Fin.lt_def]
        let pVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 rz.vec
        have hz_ap : mk rz = apartmentMap b pVec := mk_eq_apartmentMap_of_flag_basis rz hX
        rw [hz_ap] at hpos ⊢
        exact ⟨(apartmentRay b pVec (indicatorVec J)).scale (hu0 k'),
          isBusemannSubgradient_busemannComponent_pos K_set hS_span pVec (hu0 k') hpos,
          speed_apartmentRay_indicator_scale_le b pVec J (hu0 k') (hu1 k')⟩
    · push Not at hpos
      exact ⟨GeodesicRay.const z,
        isBusemannSubgradient_busemannComponent_nonpos K_set (S k') z (hu0 k') hpos.le,
        by simp [Real.sqrt_nonneg]⟩

end BusemannSubgradients

/-! ### Executable algebraic RAM primitives and incremental Busemann subgradient method -/

section ExecutableAlgorithm

variable {K : Type} [Field K] [DecidableEq K]

/-- Map a family of algebraic RAM programs over `Fin n`, collecting results into `Fin n → α`. -/
def mapFinProg {n : ℕ} {α : Type} (f : Fin n → AlgRAM K α) : AlgRAM K (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | _ + 1 => do
    let x0 ← f 0
    let rest ← mapFinProg (fun i => f i.succ)
    pure (Fin.cases x0 rest)

@[simp]
theorem evalRAM_mapFinProg {n : ℕ} {α : Type} (f : Fin n → AlgRAM K α) :
    evalRAM (mapFinProg f) = fun i => evalRAM (f i) := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ n ih =>
    ext i
    simp only [mapFinProg, evalRAM_bind, evalRAM_pure, ih]
    cases i using Fin.cases <;> rfl

@[simp]
theorem fieldOps_mapFinProg {n : ℕ} {α : Type} (f : Fin n → AlgRAM K α) :
    fieldOps (mapFinProg f) = ∑ i : Fin n, fieldOps (f i) := by
  induction n with
  | zero => simp [mapFinProg]
  | succ n ih =>
    simp only [mapFinProg, fieldOps_bind, fieldOps_pure, add_zero, ih, Fin.sum_univ_succ]

@[simp]
theorem ratOps_mapFinProg {n : ℕ} {α : Type} (f : Fin n → AlgRAM K α) :
    ratOps (mapFinProg f) = ∑ i : Fin n, ratOps (f i) := by
  induction n with
  | zero => simp [mapFinProg]
  | succ n ih =>
    simp only [mapFinProg, ratOps_bind, ratOps_pure, add_zero, ih, Fin.sum_univ_succ]

/-- Step 2-0 (`main.tex:883`): coordinatewise `p_j ← max(0, p_j - t)`. -/
def stepZeroProg {n : ℕ} (t : ℚ) (p : Fin n → ℚ) : AlgRAM K (Fin n → ℚ) :=
  mapFinProg fun j => do
    let d ← doSubQ (p j) t
    doMaxQ 0 d

theorem evalRAM_stepZeroProg {n : ℕ} (t : ℚ) (p : Fin n → ℚ) :
    evalRAM (stepZeroProg (K := K) t p) = fun j => max 0 (p j - t) := by
  ext j; simp [stepZeroProg]

@[simp]
theorem fieldOps_stepZeroProg {n : ℕ} (t : ℚ) (p : Fin n → ℚ) :
    fieldOps (stepZeroProg (K := K) t p) = 0 := by
  simp [stepZeroProg]

@[simp]
theorem ratOps_stepZeroProg {n : ℕ} (t : ℚ) (p : Fin n → ℚ) :
    ratOps (stepZeroProg (K := K) t p) = 2 * n := by
  simp [stepZeroProg, mul_comm]

/-- Helper for rational additive folds. -/
theorem foldl_add_rat {α : Type*} (f : α → ℚ) (xs : List α) (init : ℚ) :
    xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

/-- Exact rational evaluation of `busemannObj S c u` at `(V, p)`. -/
def evalBusemannObjProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (V : Matrix (Fin n) (Fin n) K) (p : Fin n → ℚ) : AlgRAM K ℚ := do
  let sumAll ← foldlRAM (fun acc i => doAddQ acc (p i)) 0 (List.finRange n)
  let pen ← foldlRAM (fun acc k => do
    let Ujs ← adaptedBasisProg V (S_mat k)
    let js := Ujs.2.take n
    let sumJ ← foldlRAM (fun s j => doAddQ s (p j)) 0 js
    let diff ← doSubQ (c k) sumJ
    let pos ← doMaxQ 0 diff
    let term ← doMulQ (u k) pos
    doAddQ acc term) 0 (List.finRange m)
  doAddQ sumAll pen

/-- Exact rational evaluation of `busemannObj S c u` at the origin `(1, 0)`. -/
def evalBusemannZeroProg {m : ℕ} (c u : Fin m → ℚ) : AlgRAM K ℚ :=
  foldlRAM (fun acc k => do
    let pos ← doMaxQ 0 (c k)
    let term ← doMulQ (u k) pos
    doAddQ acc term) 0 (List.finRange m)

theorem evalRAM_evalBusemannZeroProg {m : ℕ} (c u : Fin m → ℚ) :
    evalRAM (evalBusemannZeroProg (K := K) c u) = ∑ k : Fin m, u k * max 0 (c k) := by
  unfold evalBusemannZeroProg
  rw [evalRAM_foldlRAM]
  simp only [evalRAM_bind, evalRAM_doMaxQ, evalRAM_doMulQ, evalRAM_doAddQ]
  rw [foldl_add_rat, zero_add, ← Fin.sum_univ_def]

@[simp]
theorem fieldOps_evalBusemannZeroProg {m : ℕ} (c u : Fin m → ℚ) :
    fieldOps (evalBusemannZeroProg (K := K) c u) = 0 := by
  unfold evalBusemannZeroProg
  exact Nat.eq_zero_of_le_zero <| by
    simpa using fieldOps_foldlRAM_le (K := K) (B := 0)
      (fun acc k => do
        let pos ← doMaxQ 0 (c k)
        let term ← doMulQ (u k) pos
        doAddQ acc term)
      (fun _ _ => by simp) 0 (List.finRange m)

theorem ratOps_evalBusemannZeroProg_le {m : ℕ} (c u : Fin m → ℚ) :
    ratOps (evalBusemannZeroProg (K := K) c u) ≤ 3 * m := by
  unfold evalBusemannZeroProg
  have h := ratOps_foldlRAM_le (K := K) (B := 3)
    (fun acc k => do
      let pos ← doMaxQ 0 (c k)
      let term ← doMulQ (u k) pos
      doAddQ acc term)
    (fun _ _ => by simp) 0 (List.finRange m)
  simpa [mul_comm] using h

theorem adaptedBasis_bridge {n dk : ℕ}
    {V : Matrix (Fin n) (Fin n) K} (hV : IsUnit V.det)
    {Sk_mat : Matrix (Fin n) (Fin dk) K}
    (hli : LinearIndependent K (fun h : Fin dk => fun r : Fin n => Sk_mat r h)) :
    let U := (evalRAM (adaptedBasisProg V Sk_mat)).1
    let js := (evalRAM (adaptedBasisProg V Sk_mat)).2
    ∃ (hU : IsUnit U.det),
      js.length = dk ∧
      js.take n = js ∧
      js.Nodup ∧
      CompleteFlag.ofBasis (basisOfMatrix U hU) = CompleteFlag.ofBasis (basisOfMatrix V hV) ∧
      Submodule.span K (Set.range fun h : Fin dk => fun r : Fin n => Sk_mat r h) =
        Submodule.span K (basisOfMatrix U hU '' (js.toFinset : Set (Fin n))) := by
  dsimp only
  obtain ⟨hU, hlen, hpw, hflag, hspan⟩ := adaptedBasisProg_spec hV hli
  have hdk_le : dk ≤ n := by
    have hcard := hli.fintype_card_le_finrank
    simpa [Fintype.card_fin, Module.finrank_pi] using hcard
  have htake : (evalRAM (adaptedBasisProg V Sk_mat)).2.take n =
      (evalRAM (adaptedBasisProg V Sk_mat)).2 :=
    List.take_of_length_le (by omega)
  have hnd : (evalRAM (adaptedBasisProg V Sk_mat)).2.Nodup := hpw.imp fun h => ne_of_lt h
  have hcolU : (basisOfMatrix (evalRAM (adaptedBasisProg V Sk_mat)).1 hU : Fin n → Fin n → K) =
      fun j r => (evalRAM (adaptedBasisProg V Sk_mat)).1 r j := by
    funext j r; exact basisOfMatrix_apply _ hU j r
  have hcolV : (basisOfMatrix V hV : Fin n → Fin n → K) = fun j r => V r j := by
    funext j r; exact basisOfMatrix_apply V hV j r
  have hflag_eq : CompleteFlag.ofBasis (basisOfMatrix (evalRAM (adaptedBasisProg V Sk_mat)).1 hU) =
      CompleteFlag.ofBasis (basisOfMatrix V hV) := by
    apply CompleteFlag.ext; funext i
    simp only [CompleteFlag.ofBasis_subspace, Module.Basis.flag, hcolU, hcolV]
    exact hflag i
  have hS_eq : Submodule.span K (Set.range fun h : Fin dk => fun r : Fin n => Sk_mat r h) =
      Submodule.span K (basisOfMatrix (evalRAM (adaptedBasisProg V Sk_mat)).1 hU ''
        ((evalRAM (adaptedBasisProg V Sk_mat)).2.toFinset : Set (Fin n))) := by
    rw [← hspan, hcolU]
    congr 2; ext j; simp
  exact ⟨hU, hlen, htake, hnd, hflag_eq, hS_eq⟩

theorem evalRAM_evalBusemannObjProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c u : Fin m → ℚ) {V : Matrix (Fin n) (Fin n) K} (hV : IsUnit V.det)
    {p : Fin n → ℚ} (hp : Antitone p) :
    ((evalRAM (evalBusemannObjProg S_mat c u V p) : ℚ) : ℝ) =
      busemannObj (fun k =>
          Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
        (fun k => (c k : ℝ)) (fun k => (u k : ℝ)) (buildingPointOfMatrix V hV p hp) := by
  unfold evalBusemannObjProg
  simp only [evalRAM_bind, evalRAM_doAddQ, evalRAM_foldlRAM, evalRAM_doSubQ, evalRAM_doMaxQ,
    evalRAM_doMulQ]
  rw [foldl_add_rat p (List.finRange n) 0, zero_add, ← Fin.sum_univ_def]
  set S : Fin m → Submodule K (Fin n → K) :=
    fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
  set x := buildingPointOfMatrix V hV p hp
  have hpen_term : ∀ k : Fin m,
      ((u k * max 0 (c k -
        ((evalRAM (adaptedBasisProg V (S_mat k))).2.take n).foldl (fun s j => s + p j) 0) : ℚ)
        : ℝ) =
      (u k : ℝ) * max 0 ((c k : ℝ) + busemannSubspace (S k) x) := by
    intro k
    rw [foldl_add_rat p, zero_add]
    obtain ⟨hU, _, htake, hnd, hflag, hS_J⟩ := adaptedBasis_bridge hV (hS_li k)
    set U := (evalRAM (adaptedBasisProg V (S_mat k))).1
    set rawJs := (evalRAM (adaptedBasisProg V (S_mat k))).2
    rw [htake]
    have hx_U : x = apartmentMap (basisOfMatrix U hU) (WithLp.toLp 2 fun j => (p j : ℝ)) := by
      dsimp only [x]
      rw [buildingPointOfMatrix_eq_of_flag_eq hV hU p hp hflag.symm,
        buildingPointOfMatrix_eq_apartmentMap U hU p hp]
    have hbus : busemannSubspace (S k) x = -((rawJs.map p).sum : ℝ) := by
      rw [busemannSubspace_eq, hx_U, subspacePairing_apartmentMap_of_span_eq hS_J]
      have h1 : (∑ j ∈ rawJs.toFinset, (p j : ℝ)) = ((∑ j ∈ rawJs.toFinset, p j : ℚ) : ℝ) := by
        push_cast; rfl
      rw [h1, List.sum_toFinset p hnd]
    rw [Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, hbus]
    ring_nf
  rw [foldl_add_rat (fun k => u k * max 0 (c k -
    ((evalRAM (adaptedBasisProg V (S_mat k))).2.take n).foldl (fun s j => s + p j) 0))
    (List.finRange m) 0, zero_add, ← Fin.sum_univ_def]
  rw [Rat.cast_add, Rat.cast_sum, Rat.cast_sum, busemannObj_eq_add, busemannNegTop_eq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by rw [vec_buildingPointOfMatrix]
  · refine Finset.sum_congr rfl fun k _ => hpen_term k

theorem fieldOps_evalBusemannObjProg_le {n m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, d k ≤ n)
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (V : Matrix (Fin n) (Fin n) K) (p : Fin n → ℚ) :
    fieldOps (evalBusemannObjProg S_mat c u V p) ≤ 14 * m * n ^ 3 := by
  unfold evalBusemannObjProg
  simp only [fieldOps_bind, fieldOps_doAddQ, add_zero]
  have hs0 : fieldOps (foldlRAM (fun acc i => doAddQ (K := K) acc (p i)) 0 (List.finRange n)) = 0 :=
    Nat.eq_zero_of_le_zero <| by
      simpa using fieldOps_foldlRAM_le (K := K) (B := 0)
        (fun acc i => doAddQ (K := K) acc (p i)) (fun _ _ => by simp) 0 (List.finRange n)
  rw [hs0, zero_add]
  have h1 := fieldOps_foldlRAM_le (K := K) (B := 14 * n ^ 3)
    (fun acc k => do
      let Ujs ← adaptedBasisProg V (S_mat k)
      let js := Ujs.2.take n
      let sumJ ← foldlRAM (fun s j => doAddQ s (p j)) 0 js
      let diff ← doSubQ (c k) sumJ
      let pos ← doMaxQ 0 diff
      let term ← doMulQ (u k) pos
      doAddQ acc term)
    (fun acc k => by
      simp only [fieldOps_bind, fieldOps_doSubQ, fieldOps_doMaxQ, fieldOps_doMulQ,
        fieldOps_doAddQ, add_zero]
      have ha := fieldOps_adaptedBasisProg_le (hd k) V (S_mat k)
      have hs : fieldOps (foldlRAM (fun s j => doAddQ (K := K) s (p j)) 0
          ((evalRAM (adaptedBasisProg V (S_mat k))).2.take n)) = 0 :=
        Nat.eq_zero_of_le_zero <| by
          simpa using fieldOps_foldlRAM_le (K := K) (B := 0)
            (fun s j => doAddQ (K := K) s (p j)) (fun _ _ => by simp) 0
            ((evalRAM (adaptedBasisProg V (S_mat k))).2.take n)
      omega) 0 (List.finRange m)
  refine h1.trans ?_
  simp only [List.length_finRange]
  have : m * (14 * n ^ 3) = 14 * m * n ^ 3 := by ring
  omega

theorem ratOps_evalBusemannObjProg_le {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (V : Matrix (Fin n) (Fin n) K) (p : Fin n → ℚ) :
    ratOps (evalBusemannObjProg S_mat c u V p) ≤ n + m * (n + 4) + 1 := by
  unfold evalBusemannObjProg
  simp only [ratOps_bind, ratOps_doAddQ]
  have hs0 := ratOps_foldlRAM_le (K := K) (B := 1)
    (fun acc i => doAddQ (K := K) acc (p i)) (fun _ _ => by simp) 0 (List.finRange n)
  simp only [List.length_finRange, mul_one] at hs0
  have h1 := ratOps_foldlRAM_le (K := K) (B := n + 4)
    (fun acc k => do
      let Ujs ← adaptedBasisProg V (S_mat k)
      let js := Ujs.2.take n
      let sumJ ← foldlRAM (fun s j => doAddQ s (p j)) 0 js
      let diff ← doSubQ (c k) sumJ
      let pos ← doMaxQ 0 diff
      let term ← doMulQ (u k) pos
      doAddQ acc term)
    (fun acc k => by
      simp only [ratOps_bind, ratOps_adaptedBasisProg, ratOps_doSubQ, ratOps_doMaxQ,
        ratOps_doMulQ, ratOps_doAddQ, zero_add]
      set js := (evalRAM (adaptedBasisProg V (S_mat k))).2.take n
      have hlen : js.length ≤ n := by simp [js]
      have hs := ratOps_foldlRAM_le (K := K) (B := 1)
        (fun s j => doAddQ (K := K) s (p j)) (fun _ _ => by simp) 0 js
      omega) 0 (List.finRange m)
  simp only [List.length_finRange] at h1
  omega

/-- Single subspace inner step (Steps 2-1 to 2-5 for `k ≥ 1`, `main.tex:884-890`). -/
@[expose]
def innerSubspaceStepProg {n dk : ℕ}
    (Sk_mat : Matrix (Fin n) (Fin dk) K) (ck uk c_max t : ℚ)
    (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) :
    AlgRAM K (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) := do
  let Ujs ← adaptedBasisProg st.1 Sk_mat
  let js := Ujs.2.take n
  let sumJ ← foldlRAM (fun s j => doAddQ s (st.2 j)) 0 js
  let α ← doSubQ ck sumJ
  let le0 ← doLeQ α 0
  if le0 then
    pure st
  else
    let δ ← doMulQ t uk
    let pRaw ← mapFinProg fun j =>
      if j ∈ js then do
        let s ← doAddQ (st.2 j) δ
        doMinQ c_max s
      else
        pure (st.2 j)
    sortBasisPairProg Ujs.1 pRaw

theorem evalRAM_innerSubspaceStepProg {n dk : ℕ}
    (Sk_mat : Matrix (Fin n) (Fin dk) K) (ck uk c_max t : ℚ)
    (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) :
    evalRAM (innerSubspaceStepProg Sk_mat ck uk c_max t st) =
      let Ujs := evalRAM (adaptedBasisProg st.1 Sk_mat)
      let js := Ujs.2.take n
      let sumJ := js.foldl (fun s j => evalRAM (K := K) (doAddQ s (st.2 j))) 0
      if decide (ck - sumJ ≤ 0) then st
      else
        let pRaw : Fin n → ℚ := fun j =>
          evalRAM (K := K) (if j ∈ js then do
            let s ← doAddQ (st.2 j) (t * uk); doMinQ c_max s else pure (st.2 j))
        evalRAM (sortBasisPairProg Ujs.1 pRaw) := by
  unfold innerSubspaceStepProg
  simp only [evalRAM_bind, evalRAM_foldlRAM, evalRAM_doSubQ, evalRAM_doLeQ]
  split_ifs
  · exact evalRAM_pure st
  · simp only [evalRAM_bind, evalRAM_doMulQ, evalRAM_mapFinProg]

/-- Inner step `k ∈ Fin (m + 1)` of one outer iteration (Steps 2-0 through 2-5). -/
@[expose]
def innerStepProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max t : ℚ)
    (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) (k : Fin (m + 1)) :
    AlgRAM K (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) :=
  Fin.cases
    (do let p' ← stepZeroProg t st.2; pure (st.1, p'))
    (fun k' => innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t st)
    k

theorem evalRAM_innerStepProg_zero {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max t : ℚ)
    (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) :
    evalRAM (innerStepProg S_mat c u c_max t st 0) =
      (st.1, fun j => max 0 (st.2 j - t)) := by
  simp [innerStepProg, evalRAM_stepZeroProg]

theorem evalRAM_innerStepProg_succ {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max t : ℚ)
    (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) (k' : Fin m) :
    evalRAM (innerStepProg S_mat c u c_max t st k'.succ) =
      evalRAM (innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t st) := by
  simp [innerStepProg]

/-- Rational step size `t_i = c_max / ((m + 1) * (Nat.sqrt i + 1))` (`main.tex:872, 880`). -/
@[expose]
def stepSizeQ (m : ℕ) (c_max : ℚ) (i : ℕ) : ℚ :=
  c_max / (((m + 1 : ℕ) : ℚ) * ((Nat.sqrt i + 1 : ℕ) : ℚ))

theorem stepSizeQ_eq_div (m : ℕ) (c_max : ℚ) (i : ℕ) :
    stepSizeQ m c_max i = c_max / (((m + 1 : ℕ) : ℚ) * ((Nat.sqrt i + 1 : ℕ) : ℚ)) := rfl

theorem stepSizeQ_nonneg (m : ℕ) {c_max : ℚ} (hc : 0 ≤ c_max) (i : ℕ) :
    0 ≤ stepSizeQ m c_max i := by
  unfold stepSizeQ; positivity

/-- One outer iteration `i` of the incremental Busemann subgradient method, maintaining
`(current, best, bestVal, s)` where `s = Nat.sqrt i + 1 = ⌈√(i + 1)⌉` (`main.tex:880-899`). -/
@[expose]
def outerIterProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ)
    (state : (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) ×
      (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) × ℚ × ℕ)
    (i : ℕ) :
    AlgRAM K ((Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) ×
      (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) × ℚ × ℕ) := do
  let cur := state.1
  let best := state.2.1
  let bestVal := state.2.2.1
  let s := state.2.2.2
  let denom ← doMulQ ((m + 1 : ℕ) : ℚ) (s : ℚ)
  let t ← doDivQ c_max denom
  let p0 ← stepZeroProg t cur.2
  let cur' ← foldlRAM (fun st k' => innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t st)
    (cur.1, p0) (List.finRange m)
  let val ← evalBusemannObjProg S_mat c u cur'.1 cur'.2
  let better ← doLeQ val bestVal
  let best' := if better then cur' else best
  let bestVal' := if better then val else bestVal
  let s' := if i + 1 = s * s then s + 1 else s
  pure (cur', best', bestVal', s')

theorem evalRAM_outerIterProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ)
    (state : (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) ×
      (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) × ℚ × ℕ)
    (i : ℕ) :
    evalRAM (outerIterProg S_mat c u c_max state i) =
      let t := c_max / (((m + 1 : ℕ) : ℚ) * (state.2.2.2 : ℚ))
      let p0 := evalRAM (stepZeroProg (K := K) t state.1.2)
      let cur' := (List.finRange m).foldl
        (fun a k' => evalRAM (innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t a))
        (state.1.1, p0)
      let val := evalRAM (evalBusemannObjProg S_mat c u cur'.1 cur'.2)
      let better := decide (val ≤ state.2.2.1)
      (cur', if better then cur' else state.2.1, if better then val else state.2.2.1,
        if i + 1 = state.2.2.2 * state.2.2.2 then state.2.2.2 + 1 else state.2.2.2) := by
  unfold outerIterProg
  simp only [evalRAM_bind, evalRAM_doMulQ, evalRAM_doDivQ, evalRAM_foldlRAM,
    evalRAM_doLeQ, evalRAM_pure]

/-- **Incremental Busemann subgradient method** (`main.tex:877-895`): runs `N` outer iterations
from `x^0 = (0, X_std)` and returns `(V_best, p_best, val_best)`. -/
@[expose]
def incrementalBusemannProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ) (N : ℕ) :
    AlgRAM K ((Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) × ℚ) := do
  let init : Matrix (Fin n) (Fin n) K × (Fin n → ℚ) := (1, fun _ => 0)
  let initVal ← evalBusemannZeroProg c u
  let res ← foldlRAM (outerIterProg S_mat c u c_max) (init, init, initVal, 1) (List.range N)
  pure (res.2.1, res.2.2.1)

theorem evalRAM_incrementalBusemannProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ) (N : ℕ) :
    evalRAM (incrementalBusemannProg S_mat c u c_max N) =
      let init : Matrix (Fin n) (Fin n) K × (Fin n → ℚ) := (1, fun _ => 0)
      let initVal := evalRAM (evalBusemannZeroProg (K := K) c u)
      let res := (List.range N).foldl
        (fun a i => evalRAM (outerIterProg S_mat c u c_max a i)) (init, init, initVal, 1)
      (res.2.1, res.2.2.1) := by
  unfold incrementalBusemannProg
  simp only [evalRAM_bind, evalRAM_foldlRAM, evalRAM_pure]

/-- Explicit iteration count `N = O(c_max² n² m² ε⁻²)` guaranteeing additive accuracy `ε > 0`. -/
@[expose]
def subgradIters (n m : ℕ) (c_max ε : ℚ) : ℕ :=
  max 1 (Nat.ceil ((12 * ((m + 1 : ℕ) : ℚ) * c_max * (n : ℚ) / ε) ^ 2))

theorem subgradIters_eq_max (n m : ℕ) (c_max ε : ℚ) :
    subgradIters n m c_max ε =
      max 1 (Nat.ceil ((12 * ((m + 1 : ℕ) : ℚ) * c_max * (n : ℚ) / ε) ^ 2)) := rfl

/-- Exact pure iterate trajectory `(V^i, p^i)` of `incrementalBusemannProg`. -/
@[expose]
def subgradIterState {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ) : ℕ → Matrix (Fin n) (Fin n) K × (Fin n → ℚ)
  | 0 => (1, fun _ => 0)
  | i + 1 =>
    (List.finRange (m + 1)).foldl
      (fun st k => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) st k))
      (subgradIterState S_mat c u c_max i)

theorem subgradIterState_zero {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ) :
    subgradIterState S_mat c u c_max 0 = (1, fun _ => 0) := rfl

theorem subgradIterState_succ {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ) (i : ℕ) :
    subgradIterState S_mat c u c_max (i + 1) =
      (List.finRange (m + 1)).foldl
        (fun st k => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) st k))
        (subgradIterState S_mat c u c_max i) := rfl

/-- Intermediate state right before inner step `k ∈ Fin (m + 1)` of outer iteration `i`. -/
@[expose]
def subgradMidState {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ) (i : ℕ) (k : Fin (m + 1)) :
    Matrix (Fin n) (Fin n) K × (Fin n → ℚ) :=
  ((List.finRange (m + 1)).take k.val).foldl
    (fun st j => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) st j))
    (subgradIterState S_mat c u c_max i)

theorem subgradMidState_eq {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ) (i : ℕ) (k : Fin (m + 1)) :
    subgradMidState S_mat c u c_max i k =
      ((List.finRange (m + 1)).take k.val).foldl
        (fun st j => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) st j))
        (subgradIterState S_mat c u c_max i) := rfl

/-! ### Common denominator and polynomial rational bit-length invariant -/

/-- Positive integer common denominator of all iterate coordinates across `N` outer iterations. -/
@[expose]
def commonDenom (m N : ℕ) (c_max : ℚ) (u : Fin m → ℚ) : ℕ :=
  c_max.den * (m + 1) * (∏ k : Fin m, (u k).den) * Nat.factorial (Nat.sqrt N + 1)

theorem commonDenom_eq_mul (m N : ℕ) (c_max : ℚ) (u : Fin m → ℚ) :
    commonDenom m N c_max u =
      c_max.den * (m + 1) * (∏ k : Fin m, (u k).den) * Nat.factorial (Nat.sqrt N + 1) := rfl

theorem c_max_den_dvd_commonDenom (m N : ℕ) (c_max : ℚ) (u : Fin m → ℚ) :
    c_max.den ∣ commonDenom m N c_max u :=
  ⟨(m + 1) * (∏ l : Fin m, (u l).den) * Nat.factorial (Nat.sqrt N + 1), by
    unfold commonDenom; ring⟩

theorem commonDenom_pos (m N : ℕ) (c_max : ℚ) (u : Fin m → ℚ) :
    0 < commonDenom m N c_max u := by
  unfold commonDenom
  have h1 : 0 < c_max.den := c_max.den_pos
  have h2 : 0 < ∏ k : Fin m, (u k).den := Finset.prod_pos fun k _ => (u k).den_pos
  have h3 : 0 < Nat.factorial (Nat.sqrt N + 1) := Nat.factorial_pos _
  positivity

theorem rat_den_dvd_add {a b : ℚ} {D : ℕ} (ha : a.den ∣ D) (hb : b.den ∣ D) :
    (a + b).den ∣ D := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  have ha_eq : a * (D : ℚ) = (a.num : ℚ) * (ka : ℚ) := by
    have := Rat.mul_den_eq_num a
    rw [hka]; push_cast; linear_combination (ka : ℚ) * this
  have hb_eq : b * (D : ℚ) = (b.num : ℚ) * (kb : ℚ) := by
    have := Rat.mul_den_eq_num b
    rw [hkb]; push_cast; linear_combination (kb : ℚ) * this
  set Nz : ℤ := a.num * (ka : ℤ) + b.num * (kb : ℤ)
  have hD : (a + b) * (D : ℚ) = (Nz : ℚ) := by
    dsimp only [Nz]; push_cast; linear_combination ha_eq + hb_eq
  have hmul : ((a + b).num : ℚ) * (D : ℚ) = (Nz : ℚ) * ((a + b).den : ℚ) := by
    have h1 := Rat.mul_den_eq_num (a + b)
    linear_combination (D : ℚ) * h1.symm + ((a + b).den : ℚ) * hD
  have hmul_int : (a + b).num * (D : ℤ) = Nz * ((a + b).den : ℤ) := by exact_mod_cast hmul
  have hnat : (a + b).num.natAbs * D = Nz.natAbs * (a + b).den := by
    have h := congrArg Int.natAbs hmul_int
    simpa [Int.natAbs_mul] using h
  have hdvd : (a + b).den ∣ (a + b).num.natAbs * D := ⟨Nz.natAbs, by linarith⟩
  exact (a + b).reduced.symm.dvd_of_dvd_mul_left hdvd

theorem rat_den_dvd_sub {a b : ℚ} {D : ℕ} (ha : a.den ∣ D) (hb : b.den ∣ D) :
    (a - b).den ∣ D := by
  rw [sub_eq_add_neg]
  exact rat_den_dvd_add ha (by simpa using hb)

private theorem rat_den_dvd_mul_prod {a b : ℚ} {D₁ D₂ : ℕ} (ha : a.den ∣ D₁) (hb : b.den ∣ D₂) :
    (a * b).den ∣ D₁ * D₂ :=
  (Rat.mul_den_dvd a b).trans (Nat.mul_dvd_mul ha hb)

private theorem rat_den_dvd_div_nat {a : ℚ} {k : ℕ} (hk : k ≠ 0) :
    (a / (k : ℚ)).den ∣ a.den * k := by
  rw [div_eq_mul_inv]
  have hinv : ((k : ℚ)⁻¹).den ∣ k := by
    set q : ℚ := (k : ℚ)⁻¹
    have hqk : q * (k : ℚ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk)
    have hmul : (q.num : ℚ) * (k : ℚ) = (q.den : ℚ) := by
      have h1 := Rat.mul_den_eq_num q
      linear_combination (k : ℚ) * h1.symm + (q.den : ℚ) * hqk
    have hmul_int : q.num * (k : ℤ) = (q.den : ℤ) := by exact_mod_cast hmul
    have hnat : q.num.natAbs * k = q.den := by
      have h := congrArg Int.natAbs hmul_int
      simpa [Int.natAbs_mul] using h
    exact q.reduced.symm.dvd_of_dvd_mul_left ⟨1, by linarith⟩
  exact rat_den_dvd_mul_prod dvd_rfl hinv

private theorem stepSizeQ_den_dvd {m N i : ℕ} (hi : i ≤ N) (c_max : ℚ) :
    (stepSizeQ m c_max i).den ∣ c_max.den * (m + 1) * Nat.factorial (Nat.sqrt N + 1) := by
  unfold stepSizeQ
  have hcast : (((m + 1 : ℕ) : ℚ) * ((Nat.sqrt i + 1 : ℕ) : ℚ)) =
      (((m + 1) * (Nat.sqrt i + 1) : ℕ) : ℚ) := by push_cast; ring
  rw [hcast]
  have hne : (m + 1) * (Nat.sqrt i + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have h1 := rat_den_dvd_div_nat (a := c_max) hne
  have hsq_le : Nat.sqrt i + 1 ≤ Nat.sqrt N + 1 := Nat.add_le_add_right (Nat.sqrt_le_sqrt hi) 1
  have hfac : (Nat.sqrt i + 1) ∣ Nat.factorial (Nat.sqrt N + 1) :=
    Nat.dvd_factorial (by omega) hsq_le
  have h2 : c_max.den * ((m + 1) * (Nat.sqrt i + 1)) ∣
      c_max.den * (m + 1) * Nat.factorial (Nat.sqrt N + 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left (c_max.den * (m + 1)) hfac
  exact h1.trans h2

theorem stepSizeQ_den_dvd_common {m N i : ℕ} (hi : i ≤ N) (c_max : ℚ) (u : Fin m → ℚ) :
    (stepSizeQ m c_max i).den ∣ commonDenom m N c_max u := by
  have h1 := stepSizeQ_den_dvd (m := m) hi c_max
  unfold commonDenom
  have h2 : c_max.den * (m + 1) * Nat.factorial (Nat.sqrt N + 1) ∣
      c_max.den * (m + 1) * (∏ k : Fin m, (u k).den) * Nat.factorial (Nat.sqrt N + 1) :=
    ⟨∏ k : Fin m, (u k).den, by ring⟩
  exact h1.trans h2

theorem stepSizeQ_mul_u_den_dvd_common {m N i : ℕ} (hi : i ≤ N) (c_max : ℚ)
    (u : Fin m → ℚ) (k : Fin m) :
    (stepSizeQ m c_max i * u k).den ∣ commonDenom m N c_max u := by
  have h1 := stepSizeQ_den_dvd (m := m) hi c_max
  have h2 : (u k).den ∣ ∏ j : Fin m, (u j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have h3 := rat_den_dvd_mul_prod h1 h2
  refine h3.trans ?_
  unfold commonDenom
  have heq : c_max.den * (m + 1) * Nat.factorial (Nat.sqrt N + 1) * (∏ j : Fin m, (u j).den) =
      c_max.den * (m + 1) * (∏ j : Fin m, (u j).den) * Nat.factorial (Nat.sqrt N + 1) := by ring
  rw [heq]

private theorem bitLength_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Cslib.RAM.bitLength (∏ i ∈ s, f i) ≤ (∑ i ∈ s, Cslib.RAM.bitLength (f i)) + 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp [Cslib.RAM.bitLength]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul := Cslib.RAM.bitLength_mul_le (f a) (∏ i ∈ s, f i)
    omega

private theorem bitLength_factorial_le (k : ℕ) :
    Cslib.RAM.bitLength (Nat.factorial k) ≤ k * Cslib.RAM.bitLength k + 1 := by
  induction k with
  | zero => simp [Cslib.RAM.bitLength]
  | succ k ih =>
    rw [Nat.factorial_succ]
    have hmul := Cslib.RAM.bitLength_mul_le (k + 1) (Nat.factorial k)
    have hmono : Cslib.RAM.bitLength k ≤ Cslib.RAM.bitLength (k + 1) :=
      Cslib.RAM.bitLength_mono (Nat.le_succ k)
    have hmul2 : k * Cslib.RAM.bitLength k ≤ k * Cslib.RAM.bitLength (k + 1) :=
      Nat.mul_le_mul_left k hmono
    have hadd : (k + 1) * Cslib.RAM.bitLength (k + 1) =
        Cslib.RAM.bitLength (k + 1) + k * Cslib.RAM.bitLength (k + 1) := by ring
    omega

theorem bitLength_commonDenom_le (m N : ℕ) (c_max : ℚ) (u : Fin m → ℚ) :
    Cslib.RAM.bitLength (commonDenom m N c_max u) ≤
      ratBitLen c_max + Cslib.RAM.bitLength (m + 1) +
        (∑ k : Fin m, ratBitLen (u k)) +
        (Nat.sqrt N + 1) * Cslib.RAM.bitLength (Nat.sqrt N + 1) + 2 := by
  unfold commonDenom
  have h1 := Cslib.RAM.bitLength_mul_le
    (c_max.den * (m + 1) * ∏ k : Fin m, (u k).den) (Nat.factorial (Nat.sqrt N + 1))
  have h2 := Cslib.RAM.bitLength_mul_le (c_max.den * (m + 1)) (∏ k : Fin m, (u k).den)
  have h3 := Cslib.RAM.bitLength_mul_le c_max.den (m + 1)
  have hprod : Cslib.RAM.bitLength (∏ k : Fin m, (u k).den) ≤
      (∑ k : Fin m, ratBitLen (u k)) + 1 := by
    refine (bitLength_prod_le Finset.univ (fun k => (u k).den)).trans ?_
    have hsum : ∑ k : Fin m, Cslib.RAM.bitLength (u k).den ≤ ∑ k : Fin m, ratBitLen (u k) :=
      Finset.sum_le_sum fun k _ => by rw [ratBitLen_eq_add]; omega
    omega
  have hfac := bitLength_factorial_le (Nat.sqrt N + 1)
  have hc : Cslib.RAM.bitLength c_max.den ≤ ratBitLen c_max := by rw [ratBitLen_eq_add]; omega
  omega

/-! ### Step-size recurrence and bounds -/

theorem sqrt_succ_step (i : ℕ) :
    Nat.sqrt (i + 1) + 1 =
      if i + 1 = (Nat.sqrt i + 1) * (Nat.sqrt i + 1) then (Nat.sqrt i + 1) + 1
      else Nat.sqrt i + 1 := by
  have hle : Nat.sqrt i * Nat.sqrt i ≤ i := Nat.sqrt_le i
  have hlt : i < (Nat.sqrt i + 1) * (Nat.sqrt i + 1) := Nat.lt_succ_sqrt i
  split_ifs with heq
  · have hsqrt : Nat.sqrt (i + 1) = Nat.sqrt i + 1 := by rw [heq, Nat.sqrt_eq]
    omega
  · have hlt' : i + 1 < (Nat.sqrt i + 1) * (Nat.sqrt i + 1) := by omega
    have hle_sqrt : Nat.sqrt i ≤ Nat.sqrt (i + 1) := Nat.sqrt_le_sqrt (Nat.le_succ i)
    have hlt_sqrt : Nat.sqrt (i + 1) < Nat.sqrt i + 1 := Nat.sqrt_lt.mpr hlt'
    omega

private theorem sqrt_le_natSqrt_succ (i : ℕ) :
    Real.sqrt ((i : ℝ) + 1) ≤ ((Nat.sqrt i + 1 : ℕ) : ℝ) := by
  have hlt : i + 1 ≤ (Nat.sqrt i + 1) * (Nat.sqrt i + 1) := Nat.lt_succ_sqrt i
  have hle : (i : ℝ) + 1 ≤ ((Nat.sqrt i + 1 : ℕ) : ℝ) ^ 2 := by
    have hcast : ((i + 1 : ℕ) : ℝ) ≤ (((Nat.sqrt i + 1) * (Nat.sqrt i + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlt
    push_cast at hcast ⊢
    nlinarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hle⟩

private theorem natSqrt_succ_le_two_sqrt (i : ℕ) :
    ((Nat.sqrt i + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((i : ℝ) + 1) := by
  have hle : (Nat.sqrt i : ℝ) ≤ Real.sqrt ((i : ℝ) + 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : Nat.sqrt i * Nat.sqrt i ≤ i := Nat.sqrt_le i
    have hcast : ((Nat.sqrt i * Nat.sqrt i : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast h1
    push_cast at hcast
    nlinarith
  have h1le : (1 : ℝ) ≤ Real.sqrt ((i : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((i : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) i])
  push_cast
  linarith

theorem stepSizeQ_bounds {n m : ℕ} (hn : 1 ≤ n) {c_max : ℚ} (hc : 0 < c_max) (i : ℕ) :
    let D : ℝ := (c_max : ℝ) * Real.sqrt (n : ℝ)
    let L : ℝ := Real.sqrt (n : ℝ)
    D / (2 * L * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((i : ℝ) + 1)) ≤ (stepSizeQ m c_max i : ℝ) ∧
    (stepSizeQ m c_max i : ℝ) ≤ D / (L * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((i : ℝ) + 1)) := by
  dsimp only
  unfold stepSizeQ
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
  have hsqn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hc_pos : (0 : ℝ) < (c_max : ℝ) := Rat.cast_pos.mpr hc
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsqi_pos : (0 : ℝ) < Real.sqrt ((i : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlo := sqrt_le_natSqrt_succ i
  have hhi := natSqrt_succ_le_two_sqrt i
  constructor
  · have hEq : (c_max : ℝ) * Real.sqrt (n : ℝ) /
        (2 * Real.sqrt (n : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((i : ℝ) + 1)) =
        (c_max : ℝ) / (((m + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((i : ℝ) + 1))) := by
      field_simp [hsqn_pos.ne', hm_pos.ne', hsqi_pos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_left hc_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left hhi hm_pos.le)
  · have hEq : (c_max : ℝ) * Real.sqrt (n : ℝ) /
        (Real.sqrt (n : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((i : ℝ) + 1)) =
        (c_max : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((i : ℝ) + 1)) := by
      field_simp [hsqn_pos.ne', hm_pos.ne', hsqi_pos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_left hc_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left hlo hm_pos.le)

/-! ### Complexity bounds for `incrementalBusemannProg` (Theorem 3.5) -/

theorem fieldOps_outerIterProg_le {n m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, d k ≤ n)
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ)
    (state : (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) ×
      (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) × ℚ × ℕ)
    (i : ℕ) :
    fieldOps (outerIterProg S_mat c u c_max state i) ≤ 28 * m * n ^ 3 := by
  unfold outerIterProg
  simp only [fieldOps_bind, fieldOps_doMulQ, fieldOps_doDivQ, fieldOps_stepZeroProg,
    fieldOps_doLeQ, fieldOps_pure, zero_add, add_zero]
  set t := evalRAM (K := K) (doDivQ c_max (evalRAM (K := K) (doMulQ ((m + 1 : ℕ) : ℚ)
    (state.2.2.2 : ℚ))))
  set st0 : Matrix (Fin n) (Fin n) K × (Fin n → ℚ) :=
    (state.1.1, evalRAM (stepZeroProg (K := K) t state.1.2))
  have hinner := fieldOps_foldlRAM_le (K := K) (B := 14 * n ^ 3)
    (fun st k' => innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t st)
    (fun st k' => by
      simp only [innerSubspaceStepProg, fieldOps_bind, fieldOps_doSubQ, fieldOps_doLeQ]
      have ha := fieldOps_adaptedBasisProg_le (hd k') st.1 (S_mat k')
      have hs : fieldOps (foldlRAM (fun s j => doAddQ (K := K) s (st.2 j)) 0
          ((evalRAM (adaptedBasisProg st.1 (S_mat k'))).2.take n)) = 0 :=
        Nat.eq_zero_of_le_zero <| by
          simpa using fieldOps_foldlRAM_le (K := K) (B := 0)
            (fun s j => doAddQ (K := K) s (st.2 j)) (fun _ _ => by simp) 0
            ((evalRAM (adaptedBasisProg st.1 (S_mat k'))).2.take n)
      rw [hs]
      split_ifs
      · simp; omega
      · simp only [fieldOps_bind, fieldOps_doMulQ, fieldOps_mapFinProg,
          fieldOps_sortBasisPairProg, zero_add, add_zero]
        have hmf : ∑ j : Fin n, fieldOps (if j ∈
            (evalRAM (adaptedBasisProg st.1 (S_mat k'))).2.take n then do
              let s ← doAddQ (K := K) (st.2 j) (evalRAM (K := K) (doMulQ t (u k')))
              doMinQ c_max s
            else pure (st.2 j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by split_ifs <;> simp
        rw [hmf]; omega) st0 (List.finRange m)
  simp only [List.length_finRange] at hinner
  have heval := fieldOps_evalBusemannObjProg_le hd S_mat c u
    (evalRAM (foldlRAM (fun st k' => innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t st)
      st0 (List.finRange m))).1
    (evalRAM (foldlRAM (fun st k' => innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t st)
      st0 (List.finRange m))).2
  have h28 : m * (14 * n ^ 3) + 14 * m * n ^ 3 = 28 * m * n ^ 3 := by ring
  omega

theorem ratOps_outerIterProg_le {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ)
    (state : (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) ×
      (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) × ℚ × ℕ)
    (i : ℕ) :
    ratOps (outerIterProg S_mat c u c_max state i) ≤
      m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4 := by
  unfold outerIterProg
  simp only [ratOps_bind, ratOps_doMulQ, ratOps_doDivQ, ratOps_stepZeroProg,
    ratOps_doLeQ, ratOps_pure, add_zero]
  set t := evalRAM (K := K) (doDivQ c_max (evalRAM (K := K) (doMulQ ((m + 1 : ℕ) : ℚ)
    (state.2.2.2 : ℚ))))
  set st0 : Matrix (Fin n) (Fin n) K × (Fin n → ℚ) :=
    (state.1.1, evalRAM (stepZeroProg (K := K) t state.1.2))
  have hinner := ratOps_foldlRAM_le (K := K) (B := n * Nat.clog 2 n + 3 * n + 3)
    (fun st k' => innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t st)
    (fun st k' => by
      simp only [innerSubspaceStepProg, ratOps_bind, ratOps_adaptedBasisProg,
        ratOps_doSubQ, ratOps_doLeQ, zero_add]
      set js := (evalRAM (adaptedBasisProg st.1 (S_mat k'))).2.take n
      have hlen : js.length ≤ n := by simp [js]
      have hs := ratOps_foldlRAM_le (K := K) (B := 1)
        (fun s j => doAddQ (K := K) s (st.2 j)) (fun _ _ => by simp) 0 js
      rw [mul_one] at hs
      split_ifs
      · simp only [ratOps_pure]; omega
      · simp only [ratOps_bind, ratOps_doMulQ, ratOps_mapFinProg, evalRAM_mapFinProg]
        have hmf : ∑ j : Fin n, ratOps (if j ∈ js then do
            let s ← doAddQ (K := K) (st.2 j) (evalRAM (K := K) (doMulQ t (u k')))
            doMinQ c_max s
          else pure (st.2 j)) ≤ 2 * n := by
          calc ∑ j : Fin n, ratOps (if j ∈ js then do
                let s ← doAddQ (K := K) (st.2 j) (evalRAM (K := K) (doMulQ t (u k')))
                doMinQ c_max s
              else pure (st.2 j))
              ≤ ∑ _j : Fin n, 2 := Finset.sum_le_sum fun j _ => by split_ifs <;> simp
            _ = 2 * n := by simp [mul_comm]
        have hsort := ratOps_sortBasisPairProg_le (K := K)
          (evalRAM (adaptedBasisProg st.1 (S_mat k'))).1
          (fun j : Fin n => evalRAM (K := K) (if j ∈ js then do
            let s ← doAddQ (K := K) (st.2 j) (evalRAM (K := K) (doMulQ t (u k')))
            doMinQ c_max s else pure (st.2 j)))
        omega) st0 (List.finRange m)
  simp only [List.length_finRange] at hinner
  have heval := ratOps_evalBusemannObjProg_le S_mat c u
    (evalRAM (foldlRAM (fun st k' => innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t st)
      st0 (List.finRange m))).1
    (evalRAM (foldlRAM (fun st k' => innerSubspaceStepProg (S_mat k') (c k') (u k') c_max t st)
      st0 (List.finRange m))).2
  have hdist : m * (n * Nat.clog 2 n + 3 * n + 3) + m * (n + 4) =
      m * (n * Nat.clog 2 n + 4 * n + 7) := by ring
  omega

/-- **Theorem 3.5 (Field-operation complexity)**: `N` outer iterations of
`incrementalBusemannProg` execute at most `N * (28 * m * n³)` field operations in `K`. -/
theorem fieldOps_incrementalBusemannProg_le {n m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, d k ≤ n)
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ) (N : ℕ) :
    fieldOps (incrementalBusemannProg S_mat c u c_max N) ≤ N * (28 * m * n ^ 3) := by
  unfold incrementalBusemannProg
  simp only [fieldOps_bind, fieldOps_evalBusemannZeroProg, fieldOps_pure, zero_add, add_zero]
  have h := fieldOps_foldlRAM_le (K := K) (B := 28 * m * n ^ 3)
    (outerIterProg S_mat c u c_max) (fun st i => fieldOps_outerIterProg_le hd S_mat c u c_max st i)
    ((1, fun _ => 0), (1, fun _ => 0), evalRAM (evalBusemannZeroProg (K := K) c u), 1)
    (List.range N)
  simpa only [List.length_range] using h

/-- **Theorem 3.5 (Rational-operation complexity)**: `N` outer iterations of
`incrementalBusemannProg` execute at most
`3 * m + N * (m * (n * ⌈log₂ n⌉ + 4 * n + 7) + 3 * n + 4)` rational operations. -/
theorem ratOps_incrementalBusemannProg_le {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (c u : Fin m → ℚ) (c_max : ℚ) (N : ℕ) :
    ratOps (incrementalBusemannProg S_mat c u c_max N) ≤
      3 * m + N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) := by
  unfold incrementalBusemannProg
  simp only [ratOps_bind, ratOps_pure, add_zero]
  have h0 := ratOps_evalBusemannZeroProg_le (K := K) c u
  have h := ratOps_foldlRAM_le (K := K) (B := m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4)
    (outerIterProg S_mat c u c_max) (fun st i => ratOps_outerIterProg_le S_mat c u c_max st i)
    ((1, fun _ => 0), (1, fun _ => 0), evalRAM (evalBusemannZeroProg (K := K) c u), 1)
    (List.range N)
  simp only [List.length_range] at h
  omega

/-- Elementary bound `Nat.clog 2 n ≤ n` for all `n : ℕ`. -/
theorem nat_clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact Nat.le_of_lt (Nat.lt_two_pow_self)

end ExecutableAlgorithm

end Papers.arxiv_2608_13972
