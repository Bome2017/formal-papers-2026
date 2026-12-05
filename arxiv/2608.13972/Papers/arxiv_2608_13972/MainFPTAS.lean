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

public import Papers.arxiv_2608_13972.Algorithm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the Incremental Busemann Subgradient Method (Theorem 3.5 and Theorem 1.1)

Formalizes the exact trajectory coupling between the executable algebraic RAM algorithm
`incrementalBusemannProg` and **Theorem 2.4** (`theorem_incremental_subgradient_indexed`),
yielding **Theorem 3.5** (`thm:main_cu`, `main.tex:906-916`) and **Theorem 1.1** (`thm:main`,
`main.tex:200-206`, additive FPTAS for the fractional hitting subspace problem) of Hiroshi Hirai,
*Horospherically convex optimization for fractional subspace packing and its applications*
(`arXiv:2608.13972`).

## Main definitions

* `Papers.arxiv_2608_13972.approxHittingSubspaceProg`: executable `O(n⁵ m³ ε⁻²)` additive FPTAS
  for the fractional hitting subspace problem (**Theorem 1.1**).

## Main results

* `Papers.arxiv_2608_13972.theorem_incremental_busemann`: **Theorem 3.5** (`thm:main_cu`,
  `main.tex:906-916`), establishing `ε`-optimality, exact rational objective evaluation, and
  polynomial coordinate bit-length bounds.
* `Papers.arxiv_2608_13972.theorem_main_fptas`: **Theorem 1.1** (`thm:main`, `main.tex:200-206`),
  producing a flag-supported fractional hitting subspace within `τ* + ε` in `O(n⁵ m³ ε⁻²)`
  algebraic RAM operations.
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix EuclideanBuilding

section ConvergenceAndFPTAS

variable {K : Type} [Field K] [DecidableEq K]

omit [DecidableEq K] in
private theorem buildingPointOfMatrix_congr {n : ℕ}
    {V₁ V₂ : Matrix (Fin n) (Fin n) K} (hV₁ : IsUnit V₁.det) (hV₂ : IsUnit V₂.det)
    {p₁ p₂ : Fin n → ℚ} (hp₁ : Antitone p₁) (hp₂ : Antitone p₂)
    (hV : V₁ = V₂) (hp : p₁ = p₂) :
    buildingPointOfMatrix V₁ hV₁ p₁ hp₁ = buildingPointOfMatrix V₂ hV₂ p₂ hp₂ := by
  subst hV; subst hp; rfl

private structure StateInv {n m : ℕ} (N : ℕ) (c_max : ℚ) (u : Fin m → ℚ)
    (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) : Prop where
  hV : IsUnit st.1.det
  hp : Antitone st.2
  hbox : ∀ j : Fin n, 0 ≤ st.2 j ∧ st.2 j ≤ c_max
  hdvd : ∀ j : Fin n, (st.2 j).den ∣ commonDenom m N c_max u

private theorem innerStepProg_preserves_inv {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c u : Fin m → ℚ) {c_max : ℚ} (hc_max0 : 0 ≤ c_max) (hu0 : ∀ k, 0 ≤ u k)
    {N i : ℕ} (hi : i ≤ N)
    {st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)} (hinv : StateInv N c_max u st)
    (k : Fin (m + 1)) :
    StateInv N c_max u (evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) st k)) := by
  have ht0 : 0 ≤ stepSizeQ m c_max i := stepSizeQ_nonneg m hc_max0 i
  cases k using Fin.cases with
  | zero =>
    rw [evalRAM_innerStepProg_zero]
    refine ⟨hinv.hV, fun a b hab => max_le_max_left 0 (sub_le_sub_right (hinv.hp hab) _),
      fun j => ⟨le_max_left 0 _, max_le hc_max0 (by linarith [(hinv.hbox j).2])⟩, fun j => ?_⟩
    dsimp only
    by_cases h0 : st.2 j - stepSizeQ m c_max i ≤ 0
    · rw [max_eq_left h0]; simp
    · rw [max_eq_right (le_of_not_ge h0)]
      exact rat_den_dvd_sub (hinv.hdvd j) (stepSizeQ_den_dvd_common hi c_max u)
  | succ k' =>
    rw [evalRAM_innerStepProg_succ, evalRAM_innerSubspaceStepProg]
    dsimp only
    set Ujs := evalRAM (adaptedBasisProg st.1 (S_mat k'))
    set js := Ujs.2.take n
    obtain ⟨hU_det, _, _, _, _, _⟩ := adaptedBasis_bridge hinv.hV (hS_li k')
    split_ifs with hle0
    · exact hinv
    · set δ := stepSizeQ m c_max i * u k'
      have hδ0 : 0 ≤ δ := mul_nonneg ht0 (hu0 k')
      set pRaw : Fin n → ℚ := fun j =>
        evalRAM (K := K) (if j ∈ js then do
          let s ← doAddQ (st.2 j) δ; doMinQ c_max s else pure (st.2 j))
      obtain ⟨π, hV', hp', hp'_val, _, _⟩ := sortBasisPairProg_spec hU_det pRaw
      have hpRaw_box : ∀ j : Fin n, 0 ≤ pRaw j ∧ pRaw j ≤ c_max := by
        intro j
        dsimp only [pRaw]
        split_ifs
        · simp only [evalRAM_bind, evalRAM_doAddQ, evalRAM_doMinQ]
          exact ⟨le_min hc_max0 (by linarith [(hinv.hbox j).1]), min_le_left _ _⟩
        · simpa [evalRAM_pure] using hinv.hbox j
      have hpRaw_dvd : ∀ j : Fin n, (pRaw j).den ∣ commonDenom m N c_max u := by
        intro j
        dsimp only [pRaw]
        split_ifs
        · simp only [evalRAM_bind, evalRAM_doAddQ, evalRAM_doMinQ]
          by_cases hmin : c_max ≤ st.2 j + δ
          · rw [min_eq_left hmin]
            exact c_max_den_dvd_commonDenom m N c_max u
          · rw [min_eq_right (le_of_not_ge hmin)]
            exact rat_den_dvd_add (hinv.hdvd j) (stepSizeQ_mul_u_den_dvd_common hi c_max u k')
        · simpa [evalRAM_pure] using hinv.hdvd j
      refine ⟨hV', hp', fun j => ?_, fun j => ?_⟩
      · rw [hp'_val j]; exact hpRaw_box (π j)
      · rw [hp'_val j]; exact hpRaw_dvd (π j)

private theorem subgradIterState_inv {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c u : Fin m → ℚ) {c_max : ℚ} (hc_max0 : 0 ≤ c_max) (hu0 : ∀ k, 0 ≤ u k)
    {N : ℕ} : ∀ i ≤ N, StateInv N c_max u (subgradIterState S_mat c u c_max i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [subgradIterState_zero]
    refine ⟨by simp, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, hc_max0⟩, fun _ => by simp⟩
  | succ i ih =>
    intro hi
    have hbase := ih (Nat.le_of_succ_le hi)
    rw [subgradIterState_succ]
    suffices ∀ (xs : List (Fin (m + 1))) (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)),
        StateInv N c_max u st →
        StateInv N c_max u (xs.foldl (fun a k =>
          evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) a k)) st) from
      this _ _ hbase
    intro xs
    induction xs with
    | nil => intro st hst; exact hst
    | cons k xs ihx =>
      intro st hst
      exact ihx _ (innerStepProg_preserves_inv S_mat hS_li c u hc_max0 hu0
        (Nat.le_of_succ_le hi) hst k)

private theorem subgradMidState_inv {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c u : Fin m → ℚ) {c_max : ℚ} (hc_max0 : 0 ≤ c_max) (hu0 : ∀ k, 0 ≤ u k)
    {N i : ℕ} (hi : i ≤ N) (k : Fin (m + 1)) :
    StateInv N c_max u (subgradMidState S_mat c u c_max i k) := by
  rw [subgradMidState_eq]
  have hbase := subgradIterState_inv S_mat hS_li c u hc_max0 hu0 i hi
  suffices ∀ (xs : List (Fin (m + 1))) (st : Matrix (Fin n) (Fin n) K × (Fin n → ℚ)),
      StateInv N c_max u st →
      StateInv N c_max u (xs.foldl (fun a j =>
        evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) a j)) st) from
    this _ _ hbase
  intro xs
  induction xs with
  | nil => intro st hst; exact hst
  | cons j xs ihx =>
    intro st hst
    exact ihx _ (innerStepProg_preserves_inv S_mat hS_li c u hc_max0 hu0 hi hst j)

private theorem incrementalBusemannProg_fold_spec {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c u : Fin m → ℚ) {c_max : ℚ} (hc_max0 : 0 ≤ c_max) (hu0 : ∀ k, 0 ≤ u k)
    (N : ℕ) :
    let res := evalRAM (incrementalBusemannProg S_mat c u c_max N)
    ∃ (hV : IsUnit res.1.1.det) (hp : Antitone res.1.2),
      (∀ j : Fin n, 0 ≤ res.1.2 j ∧ res.1.2 j ≤ c_max) ∧
      (∀ j : Fin n, (res.1.2 j).den ∣ commonDenom m N c_max u) ∧
      ((res.2 : ℚ) : ℝ) =
        busemannObj (fun k =>
            Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
          (fun k => (c k : ℝ)) (fun k => (u k : ℝ))
          (buildingPointOfMatrix res.1.1 hV res.1.2 hp) ∧
      (∀ (i : ℕ) (hi : i ≤ N),
        let st := subgradIterState S_mat c u c_max i
        let hinv := subgradIterState_inv S_mat hS_li c u hc_max0 hu0 i hi
        ((res.2 : ℚ) : ℝ) ≤
          busemannObj (fun k =>
              Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
            (fun k => (c k : ℝ)) (fun k => (u k : ℝ))
            (buildingPointOfMatrix st.1 hinv.hV st.2 hinv.hp)) := by
  set S : Fin m → Submodule K (Fin n → K) :=
    fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
  set cR : Fin m → ℝ := fun k => (c k : ℝ)
  set uR : Fin m → ℝ := fun k => (u k : ℝ)
  rw [evalRAM_incrementalBusemannProg]
  dsimp only
  set init : Matrix (Fin n) (Fin n) K × (Fin n → ℚ) := (1, fun _ => 0)
  set initVal := evalRAM (evalBusemannZeroProg (K := K) c u)
  have hloop : ∀ (r : ℕ) (hr : r ≤ N),
      let stR := (List.range r).foldl (fun a i => evalRAM (outerIterProg S_mat c u c_max a i))
        (init, init, initVal, 1)
      stR.1 = subgradIterState S_mat c u c_max r ∧
      stR.2.2.2 = Nat.sqrt r + 1 ∧
      StateInv N c_max u stR.2.1 ∧
      (∃ (hVb : IsUnit stR.2.1.1.det) (hpb : Antitone stR.2.1.2),
        ((stR.2.2.1 : ℚ) : ℝ) =
          busemannObj S cR uR (buildingPointOfMatrix stR.2.1.1 hVb stR.2.1.2 hpb)) ∧
      (∀ (i : ℕ) (hir : i ≤ r),
        let sti := subgradIterState S_mat c u c_max i
        let hinvi := subgradIterState_inv S_mat hS_li c u hc_max0 hu0 i (hir.trans hr)
        ((stR.2.2.1 : ℚ) : ℝ) ≤
          busemannObj S cR uR (buildingPointOfMatrix sti.1 hinvi.hV sti.2 hinvi.hp)) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hinit_inv : StateInv N c_max u init :=
        ⟨by simp [init], fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, hc_max0⟩, fun _ => by simp [init]⟩
      have hinit_val : ((initVal : ℚ) : ℝ) =
          busemannObj S cR uR (buildingPointOfMatrix init.1 hinit_inv.hV init.2 hinit_inv.hp) := by
        dsimp only [initVal]
        rw [evalRAM_evalBusemannZeroProg, buildingPointOfMatrix_zero_eq hinit_inv.hV hinit_inv.hp,
          busemannObj_eq_add, busemannNegTop_eq]
        have hzero_sum : ∑ i : Fin n, (zero K n).vec i = 0 :=
          Finset.sum_eq_zero fun i _ => EuclideanBuilding.vec_zero i
        rw [hzero_sum, zero_add]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        have hzero_bus : busemannSubspace (S k) (zero K n) = 0 := by
          have hz : zero K n = mk ⟨0, fun _ _ _ => le_rfl, CompleteFlag.standard K n⟩ :=
            (zero_eq (K := K) (n := n)).trans (ofPair_eq _ _ _)
          rw [busemannSubspace_eq, hz, subspacePairing_mk, repSubspacePairing_eq_sum_diff]
          simp
        rw [hzero_bus, add_zero]
      refine ⟨rfl, rfl, hinit_inv, ⟨hinit_inv.hV, hinit_inv.hp, hinit_val⟩, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact le_of_eq hinit_val
    | succ r ih =>
      intro hr
      obtain ⟨hcur, hs, hbest_inv, ⟨hVb, hpb, hbest_val⟩, hmin⟩ := ih (Nat.le_of_succ_le hr)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range r).foldl (fun a i => evalRAM (outerIterProg S_mat c u c_max a i))
        (init, init, initVal, 1)
      change let stR := evalRAM (outerIterProg S_mat c u c_max prev r); _
      rw [evalRAM_outerIterProg]
      dsimp only
      have ht_eq : c_max / (((m + 1 : ℕ) : ℚ) * (prev.2.2.2 : ℚ)) = stepSizeQ m c_max r := by
        rw [hs]; rfl
      have hcur'_eq : (List.finRange m).foldl
          (fun a k' => evalRAM (innerSubspaceStepProg (S_mat k') (c k') (u k') c_max
            (c_max / (((m + 1 : ℕ) : ℚ) * (prev.2.2.2 : ℚ))) a))
          (prev.1.1, evalRAM (stepZeroProg (K := K)
            (c_max / (((m + 1 : ℕ) : ℚ) * (prev.2.2.2 : ℚ))) prev.1.2)) =
          subgradIterState S_mat c u c_max (r + 1) := by
        rw [ht_eq, subgradIterState_succ, ← hcur, List.finRange_succ, List.foldl_cons,
          List.foldl_map]
        have h0 : evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max r) prev.1 0) =
            (prev.1.1, evalRAM (stepZeroProg (K := K) (stepSizeQ m c_max r) prev.1.2)) := by
          rw [evalRAM_innerStepProg_zero, evalRAM_stepZeroProg]
        rw [h0]
        congr 1
      set cur' := (List.finRange m).foldl
        (fun a k' => evalRAM (innerSubspaceStepProg (S_mat k') (c k') (u k') c_max
          (c_max / (((m + 1 : ℕ) : ℚ) * (prev.2.2.2 : ℚ))) a))
        (prev.1.1, evalRAM (stepZeroProg (K := K)
          (c_max / (((m + 1 : ℕ) : ℚ) * (prev.2.2.2 : ℚ))) prev.1.2))
      have hcur'_inv : StateInv N c_max u cur' := by
        rw [hcur'_eq]
        exact subgradIterState_inv S_mat hS_li c u hc_max0 hu0 (r + 1) hr
      set val := evalRAM (evalBusemannObjProg S_mat c u cur'.1 cur'.2)
      have hval_eq : ((val : ℚ) : ℝ) =
          busemannObj S cR uR (buildingPointOfMatrix cur'.1 hcur'_inv.hV cur'.2 hcur'_inv.hp) :=
        evalRAM_evalBusemannObjProg S_mat hS_li c u hcur'_inv.hV hcur'_inv.hp
      have hs'_eq : (if r + 1 = prev.2.2.2 * prev.2.2.2 then prev.2.2.2 + 1 else prev.2.2.2) =
          Nat.sqrt (r + 1) + 1 := by
        rw [hs, ← sqrt_succ_step r]
      refine ⟨hcur'_eq, hs'_eq, ?_, ?_, ?_⟩
      · split_ifs
        · exact hcur'_inv
        · exact hbest_inv
      · split_ifs
        · exact ⟨hcur'_inv.hV, hcur'_inv.hp, hval_eq⟩
        · exact ⟨hVb, hpb, hbest_val⟩
      · intro i hi
        split_ifs with hle
        · rw [decide_eq_true_eq] at hle
          by_cases hir : i = r + 1
          · subst hir
            have hpt := buildingPointOfMatrix_congr hcur'_inv.hV
              (subgradIterState_inv S_mat hS_li c u hc_max0 hu0 (r + 1) hr).hV
              hcur'_inv.hp (subgradIterState_inv S_mat hS_li c u hc_max0 hu0 (r + 1) hr).hp
              (congrArg Prod.fst hcur'_eq) (congrArg Prod.snd hcur'_eq)
            rw [hval_eq, hpt]
          · have hir' : i ≤ r := by omega
            have h1 : ((val : ℚ) : ℝ) ≤ ((prev.2.2.1 : ℚ) : ℝ) := Rat.cast_le.mpr hle
            exact h1.trans (hmin i hir')
        · rw [decide_eq_true_eq] at hle
          by_cases hir : i = r + 1
          · subst hir
            have h1 : ((prev.2.2.1 : ℚ) : ℝ) ≤ ((val : ℚ) : ℝ) :=
              Rat.cast_le.mpr (le_of_not_ge hle)
            have hpt := buildingPointOfMatrix_congr hcur'_inv.hV
              (subgradIterState_inv S_mat hS_li c u hc_max0 hu0 (r + 1) hr).hV
              hcur'_inv.hp (subgradIterState_inv S_mat hS_li c u hc_max0 hu0 (r + 1) hr).hp
              (congrArg Prod.fst hcur'_eq) (congrArg Prod.snd hcur'_eq)
            rw [← hpt, ← hval_eq]
            exact h1
          · exact hmin i (by omega)
  obtain ⟨_, _, hinv, ⟨hVb, hpb, hval⟩, hmin⟩ := hloop N le_rfl
  exact ⟨hVb, hpb, hinv.hbox, hinv.hdvd, hval, hmin⟩

/-! ### Theorem 3.5 (`thm:main_cu`) -/

private theorem one_step_building_coupling {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c u : Fin m → ℚ) {c_max : ℚ} (hc_max0 : 0 ≤ c_max)
    (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k ≤ 1)
    {N i : ℕ} (hi : i ≤ N) (k : Fin (m + 1)) :
    let S : Fin m → Submodule K (Fin n → K) :=
      fun l => Submodule.span K (Set.range fun h : Fin (d l) => fun r : Fin n => S_mat l r h)
    let cR : Fin m → ℝ := fun l => (c l : ℝ)
    let uR : Fin m → ℝ := fun l => (u l : ℝ)
    let st := subgradMidState S_mat c u c_max i k
    let hinv := subgradMidState_inv S_mat hS_li c u hc_max0 hu0 hi k
    let st' := evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) st k)
    let hinv' := innerStepProg_preserves_inv S_mat hS_li c u hc_max0 hu0 hi hinv k
    let x := buildingPointOfMatrix st.1 hinv.hV st.2 hinv.hp
    let x' := buildingPointOfMatrix st'.1 hinv'.hV st'.2 hinv'.hp
    ∃ γ : GeodesicRay (EuclideanBuilding K n),
      IsBusemannSubgradient (buildingBox K n (c_max : ℝ)) (busemannComponent S cR uR k) x γ ∧
      γ.speed ≤ Real.sqrt (n : ℝ) ∧
      x' = projConvex (isClosed_buildingBox (K := K) (n := n) (c_max : ℝ))
        (nonempty_buildingBox (Rat.cast_nonneg.mpr hc_max0))
        (isGeodesicallyConvex_buildingBox (c_max : ℝ))
        (γ (stepSizeQ m c_max i : ℝ)) := by
  dsimp only
  set S : Fin m → Submodule K (Fin n → K) :=
    fun l => Submodule.span K (Set.range fun h : Fin (d l) => fun r : Fin n => S_mat l r h)
  set cR : Fin m → ℝ := fun l => (c l : ℝ)
  set uR : Fin m → ℝ := fun l => (u l : ℝ)
  set st := subgradMidState S_mat c u c_max i k
  set hinv := subgradMidState_inv S_mat hS_li c u hc_max0 hu0 hi k
  set tQ := stepSizeQ m c_max i
  have htQ0 : 0 ≤ tQ := stepSizeQ_nonneg m hc_max0 i
  have hcR0 : (0 : ℝ) ≤ (c_max : ℝ) := Rat.cast_nonneg.mpr hc_max0
  cases k using Fin.cases with
  | zero =>
    have hf0 : busemannComponent S cR uR 0 = fun z => busemannNegTop K n z :=
      funext (busemannComponent_zero S cR uR)
    let b := basisOfMatrix st.1 hinv.hV
    let pVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => (st.2 j : ℝ)
    let γ := apartmentRay b pVec (-indicatorVec Finset.univ)
    have hx_ap : buildingPointOfMatrix st.1 hinv.hV st.2 hinv.hp = apartmentMap b pVec :=
      buildingPointOfMatrix_eq_apartmentMap st.1 hinv.hV st.2 hinv.hp
    refine ⟨γ, ?_, speed_apartmentRay_negTop_le b pVec, ?_⟩
    · rw [hf0, hx_ap]
      have h := isBusemannSubgradient_busemannNegTop
        (buildingBox K n (c_max : ℝ)) b pVec zero_le_one
      have hscale : γ.scale zero_le_one = γ := by ext t <;> simp
      rw [hscale] at h
      simpa using h
    · rw [projConvex_buildingBox_eq hcR0]
      change _ = clampBox (c_max : ℝ) (apartmentRay b pVec (-indicatorVec Finset.univ) (tQ : ℝ))
      rw [apartmentRay_apply, clampBox_apartmentMap]
      have hst'_eq : evalRAM (innerStepProg S_mat c u c_max tQ st 0) =
          (st.1, fun j => max 0 (st.2 j - tQ)) := evalRAM_innerStepProg_zero S_mat c u c_max tQ st
      have hp_anti0 : Antitone (fun j : Fin n => max 0 (st.2 j - tQ)) :=
        fun a b hab => max_le_max_left 0 (sub_le_sub_right (hinv.hp hab) _)
      have hinv' := innerStepProg_preserves_inv S_mat hS_li c u hc_max0 hu0 hi hinv 0
      have hpt := buildingPointOfMatrix_congr hinv'.hV hinv.hV hinv'.hp hp_anti0
        (by rw [hst'_eq]) (by rw [hst'_eq])
      rw [hpt, buildingPointOfMatrix_eq_apartmentMap st.1 hinv.hV _ hp_anti0]
      congr 1
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, indicatorVec, Finset.mem_univ, ↓reduceIte, mul_neg, mul_one,
        Rat.cast_max, Rat.cast_zero, Rat.cast_sub, pVec]
      have hle : max (0 : ℝ) ((st.2 j : ℝ) - (tQ : ℝ)) ≤ (c_max : ℝ) := by
        have h1 : (st.2 j : ℝ) ≤ (c_max : ℝ) := Rat.cast_le.mpr (hinv.hbox j).2
        have h2 : (0 : ℝ) ≤ (tQ : ℝ) := Rat.cast_nonneg.mpr htQ0
        exact max_le hcR0 (by linarith)
      rw [← sub_eq_add_neg, min_eq_right hle]
  | succ k' =>
    have hfk : busemannComponent S cR uR k'.succ =
        fun z => uR k' * max 0 (cR k' + busemannSubspace (S k') z) :=
      funext (busemannComponent_succ S cR uR k')
    obtain ⟨hU_det, _, htake, hjs_nd, hflag, hS_J⟩ := adaptedBasis_bridge hinv.hV (hS_li k')
    set U := (evalRAM (adaptedBasisProg st.1 (S_mat k'))).1
    set rawJs := (evalRAM (adaptedBasisProg st.1 (S_mat k'))).2
    let bU := basisOfMatrix U hU_det
    let pVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => (st.2 j : ℝ)
    have hx_U : buildingPointOfMatrix st.1 hinv.hV st.2 hinv.hp = apartmentMap bU pVec := by
      rw [buildingPointOfMatrix_eq_of_flag_eq hinv.hV hU_det st.2 hinv.hp hflag.symm,
        buildingPointOfMatrix_eq_apartmentMap U hU_det st.2 hinv.hp]
    set α : ℚ := c k' - (rawJs.map st.2).sum
    have hα_eq : (α : ℝ) = cR k' + busemannSubspace (S k') (apartmentMap bU pVec) := by
      rw [busemannSubspace_eq, subspacePairing_apartmentMap_of_span_eq hS_J]
      have h1 : (∑ j ∈ rawJs.toFinset, pVec j) = ((∑ j ∈ rawJs.toFinset, st.2 j : ℚ) : ℝ) := by
        simp [pVec]
      rw [h1, List.sum_toFinset st.2 hjs_nd]
      simp [α, cR, sub_eq_add_neg]
    have huR0 : 0 ≤ uR k' := Rat.cast_nonneg.mpr (hu0 k')
    have huR1 : uR k' ≤ 1 := by
      have := Rat.cast_le (K := ℝ).mpr (hu1 k')
      simpa [uR] using this
    have hfold_sum : (rawJs.take n).foldl (fun s j => evalRAM (K := K) (doAddQ s (st.2 j))) 0 =
        (rawJs.map st.2).sum := by
      simp only [evalRAM_doAddQ]
      rw [htake, foldl_add_rat st.2 rawJs 0, zero_add]
    by_cases hα : α ≤ 0
    · refine ⟨GeodesicRay.const (buildingPointOfMatrix st.1 hinv.hV st.2 hinv.hp), ?_,
        by simp [Real.sqrt_nonneg], ?_⟩
      · rw [hfk]
        have hαR : cR k' + busemannSubspace (S k') (buildingPointOfMatrix st.1 hinv.hV st.2 hinv.hp)
            ≤ 0 := by
          rw [hx_U, ← hα_eq]; exact Rat.cast_nonpos.mpr hα
        exact isBusemannSubgradient_busemannComponent_nonpos (buildingBox K n (c_max : ℝ)) (S k')
          (buildingPointOfMatrix st.1 hinv.hV st.2 hinv.hp) huR0 hαR
      · rw [GeodesicRay.const_apply, projConvex_buildingBox_eq hcR0]
        have hst'_eq : evalRAM (innerStepProg S_mat c u c_max tQ st k'.succ) = st := by
          rw [evalRAM_innerStepProg_succ, evalRAM_innerSubspaceStepProg]
          dsimp only
          rw [hfold_sum]
          have hle_sum : c k' ≤ (rawJs.map st.2).sum := sub_nonpos.mp hα
          simp [hle_sum]
        have hinv' := innerStepProg_preserves_inv S_mat hS_li c u hc_max0 hu0 hi hinv k'.succ
        have hpt := buildingPointOfMatrix_congr hinv'.hV hinv.hV hinv'.hp hinv.hp
          (by rw [hst'_eq]) (by rw [hst'_eq])
        rw [hpt, hx_U, clampBox_apartmentMap]
        congr 1; ext j
        have hboxj := hinv.hbox j
        have h0 : (0 : ℝ) ≤ (st.2 j : ℝ) := Rat.cast_nonneg.mpr hboxj.1
        have hc : (st.2 j : ℝ) ≤ (c_max : ℝ) := Rat.cast_le.mpr hboxj.2
        simp [pVec, max_eq_right h0, min_eq_right hc]
    · push Not at hα
      let γ := (apartmentRay bU pVec (indicatorVec rawJs.toFinset)).scale huR0
      refine ⟨γ, ?_, speed_apartmentRay_indicator_scale_le bU pVec rawJs.toFinset huR0 huR1, ?_⟩
      · rw [hfk, hx_U]
        have hαR : 0 ≤ cR k' + busemannSubspace (S k') (apartmentMap bU pVec) := by
          rw [← hα_eq]; exact Rat.cast_nonneg.mpr hα.le
        exact isBusemannSubgradient_busemannComponent_pos (buildingBox K n (c_max : ℝ)) hS_J pVec
          huR0 hαR
      · rw [projConvex_buildingBox_eq hcR0]
        change _ = clampBox (c_max : ℝ)
          (((apartmentRay bU pVec (indicatorVec rawJs.toFinset)).scale huR0) (tQ : ℝ))
        rw [GeodesicRay.scale_apply, apartmentRay_apply, clampBox_apartmentMap]
        set pRaw : Fin n → ℚ := fun j =>
          if j ∈ rawJs then min c_max (st.2 j + tQ * u k') else st.2 j
        have hst'_eq : evalRAM (innerStepProg S_mat c u c_max tQ st k'.succ) =
            evalRAM (sortBasisPairProg U pRaw) := by
          rw [evalRAM_innerStepProg_succ, evalRAM_innerSubspaceStepProg]
          dsimp only
          rw [hfold_sum]
          have hnot_le : ¬(c k' ≤ (rawJs.map st.2).sum) := not_le.mpr (sub_pos.mp hα)
          simp only [sub_nonpos, hnot_le, decide_false, Bool.false_eq_true, ↓reduceIte]
          congr 2; ext j
          have htake' : (evalRAM (adaptedBasisProg st.1 (S_mat k'))).2.take n = rawJs := htake
          rw [htake']
          dsimp only [pRaw]
          split_ifs <;> simp
        obtain ⟨_, hV', hp', _, _, hpt_sort⟩ := sortBasisPairProg_spec hU_det pRaw
        have hinv' := innerStepProg_preserves_inv S_mat hS_li c u hc_max0 hu0 hi hinv k'.succ
        have hpt := buildingPointOfMatrix_congr hinv'.hV hV' hinv'.hp hp'
          (by rw [hst'_eq]) (by rw [hst'_eq])
        rw [hpt, hpt_sort hV' hp']
        congr 1; ext j
        have hboxj := hinv.hbox j
        have h0 : (0 : ℝ) ≤ (st.2 j : ℝ) := Rat.cast_nonneg.mpr hboxj.1
        have hc : (st.2 j : ℝ) ≤ (c_max : ℝ) := Rat.cast_le.mpr hboxj.2
        have hδ0 : (0 : ℝ) ≤ (tQ : ℝ) * uR k' := mul_nonneg (Rat.cast_nonneg.mpr htQ0) huR0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          indicatorVec, List.mem_toFinset, pVec, pRaw]
        split_ifs with hj
        · simp only [Rat.cast_min, Rat.cast_add, Rat.cast_mul, mul_one, uR]
          rw [max_eq_right (by linarith), mul_comm (u k' : ℝ) (tQ : ℝ)]
        · simp only [mul_zero, add_zero, max_eq_right h0, min_eq_right hc]

/-- **Theorem 3.5 (Convergence & Bit-Length)** (`thm:main_cu`, `main.tex:906-916`):
for `0 ≤ c_max`, `∀ k, c k ≤ c_max`, `0 ≤ u k ≤ 1`, and `ε > 0`, running
`incrementalBusemannProg` for `N = subgradIters n m c_max ε` iterations computes a basis-vector
pair `(V, p)` representing `(p, X) ∈ [0, c_max K^n]` with exact rational objective `val`
satisfying `busemannObj S c u (p, X) - τ*_{c, u} ≤ ε` and polynomial coordinate bit-length. -/
theorem theorem_incremental_busemann {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    (c u : Fin m → ℚ) {c_max ε : ℚ}
    (hc_max0 : 0 ≤ c_max) (hc_le : ∀ k, c k ≤ c_max)
    (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k ≤ 1) (hε : 0 < ε) :
    let N := subgradIters n m c_max ε
    let S : Fin m → Submodule K (Fin n → K) :=
      fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
    let cR : Fin m → ℝ := fun k => (c k : ℝ)
    let uR : Fin m → ℝ := fun k => (u k : ℝ)
    let res := evalRAM (incrementalBusemannProg S_mat c u c_max N)
    ∃ (hV : IsUnit res.1.1.det) (hp : Antitone res.1.2),
      let x := buildingPointOfMatrix res.1.1 hV res.1.2 hp
      x ∈ buildingBox K n (c_max : ℝ) ∧
      ((res.2 : ℚ) : ℝ) = busemannObj S cR uR x ∧
      busemannObj S cR uR x - tauStar S cR uR ≤ (ε : ℝ) ∧
      (∀ j : Fin n, ratBitLen (res.1.2 j) ≤
        Cslib.RAM.bitLength (Nat.ceil c_max) +
          2 * (ratBitLen c_max + Cslib.RAM.bitLength (m + 1) +
            (∑ k : Fin m, ratBitLen (u k)) +
            (Nat.sqrt N + 1) * Cslib.RAM.bitLength (Nat.sqrt N + 1) + 2)) := by
  classical
  dsimp only
  set N := subgradIters n m c_max ε
  set S : Fin m → Submodule K (Fin n → K) :=
    fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
  set cR : Fin m → ℝ := fun k => (c k : ℝ)
  set uR : Fin m → ℝ := fun k => (u k : ℝ)
  obtain ⟨hV, hp, hbox, hdvd, hval, hmin⟩ :=
    incrementalBusemannProg_fold_spec S_mat hS_li c u hc_max0 hu0 N
  have hmem_box : buildingPointOfMatrix _ hV _ hp ∈ buildingBox K n (c_max : ℝ) := fun j => by
    rw [vec_buildingPointOfMatrix]
    exact ⟨Rat.cast_nonneg.mpr (hbox j).1, Rat.cast_le.mpr (hbox j).2⟩
  have hbit : ∀ j : Fin n, ratBitLen ((evalRAM (incrementalBusemannProg S_mat c u c_max N)).1.2 j) ≤
      Cslib.RAM.bitLength (Nat.ceil c_max) +
        2 * (ratBitLen c_max + Cslib.RAM.bitLength (m + 1) +
          (∑ k : Fin m, ratBitLen (u k)) +
          (Nat.sqrt N + 1) * Cslib.RAM.bitLength (Nat.sqrt N + 1) + 2) := by
    intro j
    have hle_ceil : (evalRAM (incrementalBusemannProg S_mat c u c_max N)).1.2 j ≤
        (Nat.ceil c_max : ℚ) := (hbox j).2.trans (Nat.le_ceil c_max)
    have h1 := ratBitLen_of_nonneg_le_of_dvd (hbox j).1 hle_ceil
      (commonDenom_pos m N c_max u) (hdvd j)
    have h2 := bitLength_commonDenom_le m N c_max u
    omega
  refine ⟨hV, hp, hmem_box, hval, ?_, hbit⟩
  have hcR0 : (0 : ℝ) ≤ (c_max : ℝ) := Rat.cast_nonneg.mpr hc_max0
  have huR0 : ∀ k, 0 ≤ uR k := fun k => Rat.cast_nonneg.mpr (hu0 k)
  have huR1 : ∀ k, uR k ≤ 1 := fun k => by
    have := Rat.cast_le (K := ℝ).mpr (hu1 k)
    simpa [uR] using this
  have hcR_le : ∀ k, cR k ≤ (c_max : ℝ) := fun k => Rat.cast_le.mpr (hc_le k)
  obtain ⟨⟨xStar, hxStar_mem, hxStar_val⟩, _⟩ :=
    theorem_busemann_lp S cR uR hcR0 hcR_le huR0
  by_cases hdeg : n = 0 ∨ c_max = 0
  · have hzero_le : busemannObj S cR uR (zero K n) ≤ tauStar S cR uR := by
      have hx_eq : xStar = zero K n := by
        have hzero_mk : zero K n = mk ⟨0, fun _ _ _ => le_rfl, CompleteFlag.standard K n⟩ :=
          (zero_eq (K := K) (n := n)).trans (ofPair_eq _ _ _)
        rcases hdeg with rfl | rfl
        · induction xStar using EuclideanBuilding.ind with
          | h rx =>
            rw [hzero_mk]
            apply mk_eq_mk_of_rel
            exact ⟨funext fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        · induction xStar using EuclideanBuilding.ind with
          | h rx =>
            rw [hzero_mk]
            apply mk_eq_mk_of_rel
            have h0 : ∀ i : Fin n, rx.vec i = 0 := fun i => by
              have h := hxStar_mem i
              rw [vec_mk, Rat.cast_zero] at h
              linarith
            exact ⟨funext h0, fun i hi hlt => by rw [h0 i, h0 ⟨i.val + 1, hi⟩] at hlt; linarith⟩
      rw [← hx_eq, hxStar_val]
    have h0_le := hmin 0 (Nat.zero_le N)
    dsimp only at h0_le
    have hinv0 := subgradIterState_inv S_mat hS_li c u hc_max0 hu0 0 (Nat.zero_le N)
    have hpt0 : buildingPointOfMatrix (subgradIterState S_mat c u c_max 0).1
        hinv0.hV (subgradIterState S_mat c u c_max 0).2 hinv0.hp = zero K n :=
      buildingPointOfMatrix_zero_eq hinv0.hV hinv0.hp
    rw [hpt0] at h0_le
    have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
    linarith
  · push Not at hdeg
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hdeg.1
    have hc_pos : 0 < c_max := lt_of_le_of_ne hc_max0 (Ne.symm hdeg.2)
    have hN1 : 1 ≤ N := le_max_left 1 _
    set Kset := buildingBox K n (c_max : ℝ)
    have hK := isClosed_buildingBox (K := K) (n := n) (c_max : ℝ)
    have hne := nonempty_buildingBox (K := K) (n := n) hcR0
    have hconv := isGeodesicallyConvex_buildingBox (K := K) (n := n) (c_max : ℝ)
    let subgrad : ℕ → Fin (m + 1) → EuclideanBuilding K n → GeodesicRay (EuclideanBuilding K n) :=
      fun i k z =>
        if hi : i ≤ N then
          let st := subgradMidState S_mat c u c_max i k
          let hinv := subgradMidState_inv S_mat hS_li c u hc_max0 hu0 hi k
          if _ : z = buildingPointOfMatrix st.1 hinv.hV st.2 hinv.hp then
            (one_step_building_coupling S_mat hS_li c u hc_max0 hu0 hu1 hi k).choose
          else
            (exists_busemannSubgradient_component Kset S cR uR huR0 huR1 k z).choose
        else
          (exists_busemannSubgradient_component Kset S cR uR huR0 huR1 k z).choose
    have hsub : ∀ i k, ∀ z ∈ Kset,
        IsBusemannSubgradient Kset (busemannComponent S cR uR k) z (subgrad i k z) := by
      intro i k z _
      dsimp only [subgrad]
      split_ifs with hi hz
      · rw [hz]
        exact (one_step_building_coupling S_mat hS_li c u hc_max0 hu0 hu1 hi k).choose_spec.1
      · exact (exists_busemannSubgradient_component Kset S cR uR huR0 huR1 k z).choose_spec.1
      · exact (exists_busemannSubgradient_component Kset S cR uR huR0 huR1 k z).choose_spec.1
    have hspd : ∀ i k, ∀ z ∈ Kset, (subgrad i k z).speed ≤ Real.sqrt (n : ℝ) := by
      intro i k z _
      dsimp only [subgrad]
      split_ifs with hi hz
      · exact (one_step_building_coupling S_mat hS_li c u hc_max0 hu0 hu1 hi k).choose_spec.2.1
      · exact (exists_busemannSubgradient_component Kset S cR uR huR0 huR1 k z).choose_spec.2
      · exact (exists_busemannSubgradient_component Kset S cR uR huR0 huR1 k z).choose_spec.2
    have htraj : ∀ (i : ℕ) (hi : i ≤ N),
        let st := subgradIterState S_mat c u c_max i
        let hinv := subgradIterState_inv S_mat hS_li c u hc_max0 hu0 i hi
        buildingPointOfMatrix st.1 hinv.hV st.2 hinv.hp =
          incrementalSubgradientSeqIndexed hK hne hconv subgrad
            (fun j => (stepSizeQ m c_max j : ℝ)) (zero K n) i := by
      intro i
      induction i with
      | zero =>
        intro hi
        dsimp only
        rw [incrementalSubgradientSeqIndexed_zero]
        have hinv0 := subgradIterState_inv S_mat hS_li c u hc_max0 hu0 0 hi
        exact buildingPointOfMatrix_zero_eq hinv0.hV hinv0.hp
      | succ i ih =>
        intro hi
        have hi' : i ≤ N := Nat.le_of_succ_le hi
        dsimp only
        rw [incrementalSubgradientSeqIndexed_succ, incrementalSubgradientStep_eq_foldl, ← ih hi']
        have hpref : ∀ (r : ℕ) (hr : r ≤ m + 1),
            let st_r := ((List.finRange (m + 1)).take r).foldl
              (fun a k => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) a k))
              (subgradIterState S_mat c u c_max i)
            ∃ (hVr : IsUnit st_r.1.det) (hpr : Antitone st_r.2),
              buildingPointOfMatrix st_r.1 hVr st_r.2 hpr =
                ((List.finRange (m + 1)).take r).foldl
                  (fun z k => projConvex hK hne hconv (subgrad i k z (stepSizeQ m c_max i : ℝ)))
                  (buildingPointOfMatrix (subgradIterState S_mat c u c_max i).1
                    (subgradIterState_inv S_mat hS_li c u hc_max0 hu0 i hi').hV
                    (subgradIterState S_mat c u c_max i).2
                    (subgradIterState_inv S_mat hS_li c u hc_max0 hu0 i hi').hp) := by
          intro r
          induction r with
          | zero =>
            intro _
            exact ⟨(subgradIterState_inv S_mat hS_li c u hc_max0 hu0 i hi').hV,
              (subgradIterState_inv S_mat hS_li c u hc_max0 hu0 i hi').hp, rfl⟩
          | succ r ihr =>
            intro hr
            have hr_lt : r < m + 1 := Nat.lt_of_succ_le hr
            have htake : (List.finRange (m + 1)).take (r + 1) =
                (List.finRange (m + 1)).take r ++ [⟨r, hr_lt⟩] := by
              rw [List.take_succ_eq_append_getElem (by simp [hr_lt])]; simp
            obtain ⟨hVr, hpr, hpt_r⟩ := ihr (Nat.le_of_succ_le hr)
            set k : Fin (m + 1) := ⟨r, hr_lt⟩
            have hinv_k := subgradMidState_inv S_mat hS_li c u hc_max0 hu0 hi' k
            have hinv_k' := innerStepProg_preserves_inv S_mat hS_li c u hc_max0 hu0 hi' hinv_k k
            have hspec :=
              (one_step_building_coupling S_mat hS_li c u hc_max0 hu0 hu1 hi' k).choose_spec
            have hfold_eq : ((List.finRange (m + 1)).take (r + 1)).foldl
                (fun a j => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) a j))
                (subgradIterState S_mat c u c_max i) =
                evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i)
                  (subgradMidState S_mat c u c_max i k) k) := by
              rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
            have hV_next : IsUnit (((List.finRange (m + 1)).take (r + 1)).foldl
                (fun a j => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) a j))
                (subgradIterState S_mat c u c_max i)).1.det := by
              rw [hfold_eq]; exact hinv_k'.hV
            have hp_next : Antitone (((List.finRange (m + 1)).take (r + 1)).foldl
                (fun a j => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) a j))
                (subgradIterState S_mat c u c_max i)).2 := by
              rw [hfold_eq]; exact hinv_k'.hp
            refine ⟨hV_next, hp_next, ?_⟩
            have hpt_next := buildingPointOfMatrix_congr hV_next hinv_k'.hV hp_next hinv_k'.hp
              (congrArg Prod.fst hfold_eq) (congrArg Prod.snd hfold_eq)
            rw [hpt_next, htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hpt_r]
            have hpt_mid : buildingPointOfMatrix
                (((List.finRange (m + 1)).take r).foldl
                  (fun a j => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) a j))
                  (subgradIterState S_mat c u c_max i)).1 hVr
                (((List.finRange (m + 1)).take r).foldl
                  (fun a j => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) a j))
                  (subgradIterState S_mat c u c_max i)).2 hpr =
                buildingPointOfMatrix (subgradMidState S_mat c u c_max i k).1 hinv_k.hV
                  (subgradMidState S_mat c u c_max i k).2 hinv_k.hp := rfl
            rw [hpt_mid]
            have hsub_eq : subgrad i k
                (buildingPointOfMatrix (subgradMidState S_mat c u c_max i k).1 hinv_k.hV
                  (subgradMidState S_mat c u c_max i k).2 hinv_k.hp) =
                (one_step_building_coupling S_mat hS_li c u hc_max0 hu0 hu1 hi' k).choose := by
              dsimp only [subgrad]
              simp only [hi', ↓reduceDIte]
            rw [hsub_eq]
            exact hspec.2.2
        obtain ⟨hVf, hpf, hpt_f⟩ := hpref (m + 1) le_rfl
        have htake_all : (List.finRange (m + 1)).take (m + 1) = List.finRange (m + 1) := by simp
        have hst_eq : ((List.finRange (m + 1)).take (m + 1)).foldl
            (fun a k => evalRAM (innerStepProg S_mat c u c_max (stepSizeQ m c_max i) a k))
            (subgradIterState S_mat c u c_max i) =
            subgradIterState S_mat c u c_max (i + 1) := by
          rw [htake_all]; rfl
        have hinv_succ := subgradIterState_inv S_mat hS_li c u hc_max0 hu0 (i + 1) hi
        have hpt_eq := buildingPointOfMatrix_congr hinv_succ.hV hVf hinv_succ.hp hpf
          (congrArg Prod.fst hst_eq.symm) (congrArg Prod.snd hst_eq.symm)
        rw [hpt_eq, hpt_f, htake_all]
    have hL_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hD_pos : 0 < (c_max : ℝ) * Real.sqrt (n : ℝ) :=
      mul_pos (Rat.cast_pos.mpr hc_pos) hL_pos
    obtain ⟨iStar, hiStar_mem, hiStar_bound⟩ := theorem_incremental_subgradient_indexed
      hK hne hconv hD_pos hL_pos
      (fun x hx y hy => dist_le_of_mem_buildingBox hcR0 hx hy)
      hsub hspd (zero_mem_buildingBox hcR0) hxStar_mem
      (fun i => (stepSizeQ_bounds hn hc_pos i).1)
      (fun i => (stepSizeQ_bounds hn hc_pos i).2) hN1
    have hiStar_le : iStar ≤ N := (Finset.mem_Icc.mp hiStar_mem).2
    rw [sum_busemannComponent, sum_busemannComponent, hxStar_val, ← htraj iStar hiStar_le]
      at hiStar_bound
    have hbest_le : busemannObj S cR uR (buildingPointOfMatrix _ hV _ hp) ≤
        busemannObj S cR uR (buildingPointOfMatrix (subgradIterState S_mat c u c_max iStar).1
          (subgradIterState_inv S_mat hS_li c u hc_max0 hu0 iStar hiStar_le).hV
          (subgradIterState S_mat c u c_max iStar).2
          (subgradIterState_inv S_mat hS_li c u hc_max0 hu0 iStar hiStar_le).hp) := by
      rw [← hval]; exact hmin iStar hiStar_le
    have hlog3 : Real.log 3 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hnum_le : 4 * (1 + Real.log 3) * ((m + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        ((c_max : ℝ) * Real.sqrt (n : ℝ)) ≤
        12 * ((m + 1 : ℕ) : ℝ) * (c_max : ℝ) * (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      have h1 : 4 * (1 + Real.log 3) ≤ 12 := by linarith
      have h2 : 4 * (1 + Real.log 3) * ((m + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
          ((c_max : ℝ) * Real.sqrt (n : ℝ)) =
          4 * (1 + Real.log 3) * (((m + 1 : ℕ) : ℝ) * (c_max : ℝ) * (n : ℝ)) := by
        calc 4 * (1 + Real.log 3) * ((m + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
              ((c_max : ℝ) * Real.sqrt (n : ℝ))
            = 4 * (1 + Real.log 3) * ((m + 1 : ℕ) : ℝ) * (c_max : ℝ) *
                (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ = 4 * (1 + Real.log 3) * (((m + 1 : ℕ) : ℝ) * (c_max : ℝ) * (n : ℝ)) := by
                rw [hsq]; ring
      rw [h2]
      have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * (c_max : ℝ) * (n : ℝ) := by positivity
      nlinarith
    have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
    have hsqN_ge : 12 * ((m + 1 : ℕ) : ℝ) * (c_max : ℝ) * (n : ℝ) / (ε : ℝ) ≤
        Real.sqrt ((N : ℝ) + 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hceil : ((12 * ((m + 1 : ℕ) : ℚ) * c_max * (n : ℚ) / ε) ^ 2 : ℚ) ≤ (N : ℚ) := by
        have h1 : Nat.ceil ((12 * ((m + 1 : ℕ) : ℚ) * c_max * (n : ℚ) / ε) ^ 2) ≤ N :=
          le_max_right _ _
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have hcast : (12 * ((m + 1 : ℕ) : ℝ) * (c_max : ℝ) * (n : ℝ) / (ε : ℝ)) ^ 2 ≤ (N : ℝ) := by
        exact_mod_cast hceil
      linarith
    have hbound_le : 4 * (1 + Real.log 3) * ((m + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        ((c_max : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt ((N : ℝ) + 2) ≤ (ε : ℝ) := by
      have hsqN_pos : 0 < Real.sqrt ((N : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hsqN_pos]
      have h1 := (div_le_iff₀ hεR).mp hsqN_ge
      linarith
    linarith

/-! ### Theorem 1.1 (`thm:main`): Additive FPTAS for fractional hitting subspace -/

private theorem subgradIters_one_mul_le {n m : ℕ} (hm1 : 1 ≤ m) {ε : ℚ} (hε : 0 < ε)
    (htriv : ε < (n : ℚ)) :
    (((subgradIters n m 1 ε + 1) * (47 * m * n ^ 3) + 1 : ℕ) : ℝ) ≤
      30000 * (n : ℝ) ^ 5 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 + 1 := by
  set N := subgradIters n m 1 ε
  have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hn_gt_ε : (ε : ℝ) < (n : ℝ) := by exact_mod_cast htriv
  have hne_ge1 : (1 : ℝ) ≤ (n : ℝ) * (ε : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hεR]; exact hn_gt_ε.le
  have hceil_lt : (Nat.ceil ((12 * ((m + 1 : ℕ) : ℚ) * 1 * (n : ℚ) / ε) ^ 2) : ℝ) <
      (12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) / (ε : ℝ)) ^ 2 + 1 := by
    have h1 := Nat.ceil_lt_add_one (a := (12 * ((m + 1 : ℕ) : ℚ) * 1 * (n : ℚ) / ε) ^ 2)
      (by positivity)
    have h2 : (Nat.ceil ((12 * ((m + 1 : ℕ) : ℚ) * 1 * (n : ℚ) / ε) ^ 2) : ℝ) <
        (((12 * ((m + 1 : ℕ) : ℚ) * 1 * (n : ℚ) / ε) ^ 2 + 1 : ℚ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    simpa using h2
  have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    push_cast; linarith
  have hbase_ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by
    have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hsq : (1 : ℝ) ≤ ((n : ℝ) * (ε : ℝ)⁻¹) ^ 2 := by nlinarith
    have : ((n : ℝ) * (ε : ℝ)⁻¹) ^ 2 = (n : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by ring
    nlinarith
  have hN_real : (N : ℝ) ≤ max 1 ((12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) / (ε : ℝ)) ^ 2 + 1) := by
    rw [show N = subgradIters n m 1 ε from rfl, subgradIters_eq_max, Nat.cast_max, Nat.cast_one]
    exact max_le_max_left 1 hceil_lt.le
  have hsq_le : (12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) / (ε : ℝ)) ^ 2 ≤
      576 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by
    rw [div_eq_mul_inv]
    have h1 : 12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) * (ε : ℝ)⁻¹ ≤
        24 * (m : ℝ) * (n : ℝ) * (ε : ℝ)⁻¹ := by
      have hnn : 0 ≤ (n : ℝ) * (ε : ℝ)⁻¹ := by positivity
      nlinarith
    have h2 : (12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) * (ε : ℝ)⁻¹) ^ 2 ≤
        (24 * (m : ℝ) * (n : ℝ) * (ε : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hmax_le : max (1 : ℝ) ((12 * ((m + 1 : ℕ) : ℝ) * (n : ℝ) / (ε : ℝ)) ^ 2 + 1) ≤
      576 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 + 1 :=
    max_le (by linarith) (by linarith)
  have hN_le : (N : ℝ) + 1 ≤ 580 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by linarith
  have hmul_le : ((N : ℝ) + 1) * (47 * (m : ℝ) * (n : ℝ) ^ 3) ≤
      30000 * (n : ℝ) ^ 5 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hN_le
      (by positivity : (0 : ℝ) ≤ 47 * (m : ℝ) * (n : ℝ) ^ 3)
    have h2 : 580 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((ε : ℝ)⁻¹) ^ 2 *
        (47 * (m : ℝ) * (n : ℝ) ^ 3) =
        27260 * (n : ℝ) ^ 5 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by ring
    rw [h2] at h1
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 5 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by positivity
    linarith
  push_cast
  linarith

/-- **Additive FPTAS for the fractional hitting subspace problem** (**Theorem 1.1**, `thm:main`,
`main.tex:200-206`): returns an invertible basis matrix `V` and antitone rational vector `p`
encoding a flag-supported fractional hitting subspace `λ = dualFinsuppOfMatrix V hV p hp`
with objective `≤ τ* + ε`. -/
def approxHittingSubspaceProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K) (ε : ℚ) :
    AlgRAM K (Matrix (Fin n) (Fin n) K × (Fin n → ℚ)) := do
  let triv ← doLeQ (n : ℚ) ε
  if triv then
    pure (1, fun _ => 1)
  else
    let N := subgradIters n m 1 ε
    let res ← incrementalBusemannProg S_mat (fun _ => 1) (fun _ => 1) 1 N
    recoverZeroPenaltyProg S_mat (fun _ => 1) res.1.1 res.1.2

/-- **Theorem 1.1** (`thm:main`, `main.tex:200-206`):
for any collection of nonzero subspaces `S_1, …, S_m ⊆ K^n` given by linearly independent column
basis matrices and any `ε > 0`, `approxHittingSubspaceProg S_mat ε` computes in
`O(n⁵ m³ ε⁻²)` algebraic RAM operations a flag-supported fractional hitting subspace `λ`
satisfying `∑_X λ(X) dim X ≤ τ* + ε`. -/
theorem theorem_main_fptas {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hd_pos : ∀ k, 1 ≤ d k)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    {ε : ℚ} (hε : 0 < ε) :
    let S : Fin m → Submodule K (Fin n → K) :=
      fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
    let res := evalRAM (approxHittingSubspaceProg S_mat ε)
    ∃ (hV : IsUnit res.1.det) (hp : Antitone res.2),
      let lam := dualFinsuppOfMatrix res.1 hV res.2 hp
      IsFractionalHittingSubspace S lam ∧
      (∀ X ∈ lam.support, ∀ Y ∈ lam.support, X ≤ Y ∨ Y ≤ X) ∧
      hittingObj lam ≤ tauStarUnweighted S + (ε : ℝ) ∧
      (1 ≤ n → 1 ≤ m →
        (totalOps (approxHittingSubspaceProg S_mat ε) : ℝ) ≤
          30000 * (n : ℝ) ^ 5 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 + 1) := by
  dsimp only
  set S : Fin m → Submodule K (Fin n → K) :=
    fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
  have hd : ∀ k, d k ≤ n := fun k => by
    have hcard := (hS_li k).fintype_card_le_finrank
    simpa [Fintype.card_fin, Module.finrank_pi] using hcard
  have hS_dim : ∀ k, Module.finrank K (S k) = d k := fun k => by
    have hfr := finrank_span_eq_card (hS_li k)
    simpa [S, Fintype.card_fin] using hfr
  have htau_nn : 0 ≤ tauStarUnweighted S := by
    have h0 : IsPrimalFeasible S (fun _ => 1) (fun _ => 0) :=
      ⟨fun X => by simp, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    have hle := primalObj_le_tauStar (S := S) (c := fun _ => (1 : ℝ)) (u := fun _ => (1 : ℝ))
      (fun _ => zero_le_one) h0
    rw [primalObj_eq_sum, ← tauStarUnweighted_eq_tauStar] at hle
    simpa using hle
  unfold approxHittingSubspaceProg
  simp only [evalRAM_bind, evalRAM_doLeQ]
  by_cases htriv : (n : ℚ) ≤ ε
  · simp only [htriv, decide_true, ↓reduceIte, evalRAM_pure]
    have hV1 : IsUnit (1 : Matrix (Fin n) (Fin n) K).det := by simp
    have hp1 : Antitone (fun _ : Fin n => (1 : ℚ)) := fun _ _ _ => le_rfl
    refine ⟨hV1, hp1, ?_, dualFinsuppOfMatrix_support_chain 1 hV1 _ hp1, ?_, ?_⟩
    · refine ⟨dualFinsuppOfMatrix_nonneg 1 hV1 hp1 (fun _ => zero_le_one), fun k => ?_⟩
      rw [dualFinsuppOfMatrix_subspace (S k) 1 hV1 (fun _ => 1) hp1, busemannSubspace_eq, neg_neg]
      obtain ⟨Y, hY_S⟩ := CompleteFlag.exists_containing_subspace (S k)
      obtain ⟨b, hb⟩ := Y.exists_basis
      set r := Module.finrank K (S k)
      have hr : r ≤ n := by simpa [Module.finrank_pi] using Submodule.finrank_le (S k)
      let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < r
      have hS_J : S k = Submodule.span K (b '' (J : Set (Fin n))) := by
        rw [← hY_S, ← hb, CompleteFlag.ofBasis_subspace, Module.Basis.flag]
        congr 2; ext i; simp [J, Fin.lt_def, r]
      have hpt_ap : buildingPointOfMatrix (1 : Matrix (Fin n) (Fin n) K) hV1
          (fun _ : Fin n => (1 : ℚ)) hp1 =
          apartmentMap b (WithLp.toLp 2 fun _ : Fin n => (1 : ℝ)) := by
        have hanti1 : Antitone (fun i : Fin n =>
            (WithLp.toLp 2 fun _ : Fin n => (1 : ℝ) : EuclideanSpace ℝ (Fin n)) (Equiv.refl _ i)) :=
          fun _ _ _ => le_rfl
        have hcast1 : (WithLp.toLp 2 fun _ : Fin n => ((1 : ℚ) : ℝ)) =
            (WithLp.toLp 2 fun _ : Fin n => (1 : ℝ)) := by ext i; simp
        rw [buildingPointOfMatrix_eq_apartmentMap 1 hV1 _ hp1, hcast1,
          apartmentMap_eq_of_antitone (basisOfMatrix 1 hV1) _ hanti1,
          apartmentMap_eq_of_antitone b _ hanti1, ofPair_eq, ofPair_eq]
        apply mk_eq_mk_of_rel
        exact ⟨funext fun _ => by simp, fun _ _ hlt => by simp at hlt⟩
      rw [hpt_ap, subspacePairing_apartmentMap_of_span_eq hS_J]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hJcard : J.card = r := by
        refine (Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun a ha => ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hr⟩,
            by simp [Finset.mem_range.mp ha], rfl⟩)).trans (Finset.card_range r)
      rw [hJcard]
      have hpos : 1 ≤ r := by dsimp only [r]; rw [hS_dim k]; exact hd_pos k
      exact_mod_cast hpos
    · rw [dualFinsuppOfMatrix_hittingObj 1 hV1 (fun _ => 1) hp1, busemannNegTop_eq]
      simp only [vec_buildingPointOfMatrix, Rat.cast_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hle : (n : ℝ) ≤ (ε : ℝ) := by exact_mod_cast htriv
      linarith
    · intro _ _
      rw [totalOps_eq_fieldOps_add_ratOps]
      simp only [fieldOps_bind, fieldOps_doLeQ, ratOps_bind, ratOps_doLeQ, evalRAM_doLeQ,
        htriv, decide_true, ↓reduceIte, fieldOps_pure, ratOps_pure, zero_add, add_zero,
        Nat.cast_one]
      have hnn : (0 : ℝ) ≤ 30000 * (n : ℝ) ^ 5 * (m : ℝ) ^ 3 * ((ε : ℝ)⁻¹) ^ 2 := by positivity
      linarith
  · simp only [htriv, decide_false, Bool.false_eq_true, ↓reduceIte, evalRAM_bind]
    push Not at htriv
    set N := subgradIters n m 1 ε
    obtain ⟨hV1, hp1, hbox1, _, hacc1, _⟩ := theorem_incremental_busemann S_mat hS_li
      (fun _ => 1) (fun _ => 1) zero_le_one (fun _ => le_rfl)
      (fun _ => zero_le_one) (fun _ => le_rfl) hε
    set res1 := evalRAM (incrementalBusemannProg S_mat (fun _ => 1) (fun _ => 1) 1 N)
    have hp1_box : ∀ i : Fin n, 0 ≤ res1.1.2 i ∧ res1.1.2 i ≤ 1 := fun i => by
      have hi := hbox1 i
      rw [vec_buildingPointOfMatrix] at hi
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    obtain ⟨hV2, hp2, hp2_box, hzero2, hobj2⟩ :=
      recoverZeroPenaltyProg_spec S_mat hd_pos hS_li (fun _ => 1) (fun _ => le_rfl) hV1 hp1 hp1_box
    refine ⟨hV2, hp2, ?_, dualFinsuppOfMatrix_support_chain _ hV2 _ hp2, ?_, ?_⟩
    · refine ⟨dualFinsuppOfMatrix_nonneg _ hV2 hp2 (fun i => (hp2_box i).1), fun k => ?_⟩
      rw [dualFinsuppOfMatrix_subspace (S k) _ hV2 _ hp2]
      have hk := hzero2 k
      simp only [Rat.cast_one] at hk
      linarith
    · rw [dualFinsuppOfMatrix_hittingObj _ hV2 _ hp2]
      have hbus1 : busemannNegTop K n (buildingPointOfMatrix res1.1.1 hV1 res1.1.2 hp1) +
          ∑ k : Fin m, max 0 ((1 : ℝ) +
            busemannSubspace (S k) (buildingPointOfMatrix res1.1.1 hV1 res1.1.2 hp1)) =
          busemannObj S (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
            (buildingPointOfMatrix res1.1.1 hV1 res1.1.2 hp1) := by
        rw [busemannObj_eq_add]; simp
      have htau_eq : tauStar S (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = tauStarUnweighted S := rfl
      simp only [Rat.cast_one] at hobj2 hacc1
      linarith
    · intro hn1 hm1
      rw [totalOps_eq_fieldOps_add_ratOps]
      simp only [fieldOps_bind, fieldOps_doLeQ, ratOps_bind, ratOps_doLeQ, evalRAM_doLeQ,
        not_le.mpr htriv, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      have hf1 := fieldOps_incrementalBusemannProg_le hd S_mat (fun _ => 1) (fun _ => 1) 1 N
      have hr1 := ratOps_incrementalBusemannProg_le S_mat (fun _ => 1) (fun _ => 1) 1 N
      have hf2 := fieldOps_recoverZeroPenaltyProg_le hd S_mat (fun _ => 1) res1.1.1 res1.1.2
      have hr2 := ratOps_recoverZeroPenaltyProg_le S_mat (fun _ => 1) res1.1.1 res1.1.2
      have hclog : Nat.clog 2 n ≤ n := nat_clog_two_le n
      have hper : 28 * m * n ^ 3 + (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) ≤
          47 * m * n ^ 3 := by
        have h1 : n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n hclog
        have h2 : n * n ≤ n ^ 3 := by nlinarith
        have h3 : n ≤ n ^ 3 := by nlinarith
        have h4 : 1 ≤ m * n ^ 3 := by nlinarith
        have h5 : m * (n * Nat.clog 2 n + 4 * n + 7) ≤ m * (12 * n ^ 3) :=
          Nat.mul_le_mul_left m (by nlinarith)
        have h6 : 3 * n + 4 ≤ 7 * m * n ^ 3 := by nlinarith
        nlinarith
      have hrec : 3 * m + 14 * m * n ^ 3 + m * (n * Nat.clog 2 n + n + 3) ≤ 22 * m * n ^ 3 := by
        have h1 : n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n hclog
        have h2 : m * (n * Nat.clog 2 n + n + 3) ≤ m * (5 * n ^ 3) :=
          Nat.mul_le_mul_left m (by nlinarith)
        have hn3 : 1 ≤ n ^ 3 := by nlinarith
        have h3 : 3 * m ≤ 3 * m * n ^ 3 := by nlinarith
        nlinarith
      have htot_nat : fieldOps (incrementalBusemannProg S_mat (fun _ => 1) (fun _ => 1) 1 N) +
          fieldOps (recoverZeroPenaltyProg S_mat (fun _ => 1) res1.1.1 res1.1.2) +
          (1 + (ratOps (incrementalBusemannProg S_mat (fun _ => 1) (fun _ => 1) 1 N) +
            ratOps (recoverZeroPenaltyProg S_mat (fun _ => 1) res1.1.1 res1.1.2))) ≤
          (N + 1) * (47 * m * n ^ 3) + 1 := by
        have hsum1 : N * (28 * m * n ^ 3) +
            N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) ≤ N * (47 * m * n ^ 3) := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left N hper
        have hrec47 : 22 * m * n ^ 3 ≤ 47 * m * n ^ 3 := by nlinarith
        have hmul_add : (N + 1) * (47 * m * n ^ 3) = N * (47 * m * n ^ 3) + 47 * m * n ^ 3 := by
          ring
        omega
      exact (Nat.cast_le.mpr htot_nat).trans (subgradIters_one_mul_le hm1 hε htriv)

/-- Every coordinate of the rational vector returned by `approxHittingSubspaceProg` lies
in `[0, 1]`. -/
theorem approxHittingSubspaceProg_box {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hd_pos : ∀ k, 1 ≤ d k)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h))
    {ε : ℚ} (hε : 0 < ε) :
    ∀ j : Fin n,
      0 ≤ (evalRAM (approxHittingSubspaceProg S_mat ε)).2 j ∧
        (evalRAM (approxHittingSubspaceProg S_mat ε)).2 j ≤ 1 := by
  unfold approxHittingSubspaceProg
  simp only [evalRAM_bind, evalRAM_doLeQ]
  by_cases htriv : (n : ℚ) ≤ ε
  · intro j
    simp [htriv]
  · simp only [htriv, decide_false, Bool.false_eq_true, ↓reduceIte, evalRAM_bind]
    set N := subgradIters n m 1 ε
    obtain ⟨hV1, hp1, hbox1, _, _, _⟩ := theorem_incremental_busemann S_mat hS_li
      (fun _ => 1) (fun _ => 1) zero_le_one (fun _ => le_rfl)
      (fun _ => zero_le_one) (fun _ => le_rfl) hε
    set res1 := evalRAM (incrementalBusemannProg S_mat (fun _ => 1) (fun _ => 1) 1 N)
    have hp1_box : ∀ i : Fin n, 0 ≤ res1.1.2 i ∧ res1.1.2 i ≤ 1 := fun i => by
      have hi := hbox1 i
      rw [vec_buildingPointOfMatrix] at hi
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    obtain ⟨_, _, hp2_box, _, _⟩ :=
      recoverZeroPenaltyProg_spec S_mat hd_pos hS_li (fun _ => 1) (fun _ => le_rfl) hV1 hp1 hp1_box
    exact hp2_box

end ConvergenceAndFPTAS

end Papers.arxiv_2608_13972
