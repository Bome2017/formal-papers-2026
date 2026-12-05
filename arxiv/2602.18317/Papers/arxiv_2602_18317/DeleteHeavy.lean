module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_18317.BFS

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 2 (`lem:delete-heavy`): Eliminating `γ`-Heavy Vertices (`arXiv:2602.18317`, Section 2)

Formalizes Lemma 2 (`lem:delete-heavy`, `main.tex:416-420`) via a self-contained double-counting
greedy hitting-set argument under standard Lean axioms, together with explicit counterexamples for
the literal zero-weight (`w(I) = 0`) and single-vertex (`n = 1`) boundary cases.

## Main definitions

* `Papers.arxiv_2602_18317.heavyCoverBound`: cardinality bound `⌈γ⁻¹ ln n⌉` for `n ≥ 2` and `1`
  for `n ≤ 1`.
* `Papers.arxiv_2602_18317.timedSubsetsUpTo`: step-counted enumeration of subsets of size `≤ k`.
* `Papers.arxiv_2602_18317.enumerateHeavyCover`: step-counted independent-set enumerator
  (`lem:delete-heavy`).

## Main results

* `Papers.arxiv_2602_18317.counterexample_delete_heavy_zero_weight`,
  `Papers.arxiv_2602_18317.counterexample_delete_heavy_one_vertex`: literal boundary
  counterexamples for `lem:delete-heavy`.
* `Papers.arxiv_2602_18317.exists_small_heavy_cover`: double-counting greedy hitting-set lemma.
* `Papers.arxiv_2602_18317.lemma_delete_heavy`: correctness, family-size bound, and
  `n ^ O(log n / γ)` time bound for `enumerateHeavyCover`.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

section DeleteHeavy

variable {V : Type*}

/-- Literal boundary counterexample 1 for `lem:delete-heavy` (`main.tex:416-420`): when `w(I) = 0`
(here `I = ∅` on `K_2` with zero weights), every vertex is `γ`-heavy with respect to `I`, yet the
only subset `I' ⊆ I` is `∅`, whose closed neighborhood is empty. -/
theorem counterexample_delete_heavy_zero_weight :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Fin 2 → ℝ := fun _ ↦ 0
    let I : Finset (Fin 2) := ∅
    (∀ v, 0 ≤ w v) ∧ G.IsIndepSet (I : Set (Fin 2)) ∧
      ¬ ∃ I' : Finset (Fin 2), I' ⊆ I ∧
        ∀ v : Fin 2, IsGammaHeavy G w (1 / 2) I v → ∃ u ∈ I', v = u ∨ G.Adj u v := by
  refine ⟨fun _ ↦ le_rfl, by simp, ?_⟩
  rintro ⟨I', hsub, hcov⟩
  have hI' : I' = ∅ := Finset.subset_empty.mp hsub
  have h0 : IsGammaHeavy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (1 / 2) ∅ 0 := by
    rw [isGammaHeavy_iff, closedNbhdWeight_eq_sum]
    simp [vertexSetWeight_empty]
  obtain ⟨u, hu, _⟩ := hcov 0 h0
  simp [hI'] at hu

/-- Literal boundary counterexample 2 for `lem:delete-heavy` (`main.tex:416-420`): when `n = 1`
(here `K_1` with `w(0) = 1`, `I = {0}`, `w(I) = 1 > 0`), `⌈γ⁻¹ · log 1⌉ = 0`, so no subset `I'`
of size at most `⌈γ⁻¹ · log 1⌉` can cover the `γ`-heavy vertex `0`. -/
theorem counterexample_delete_heavy_one_vertex :
    let G : SimpleGraph (Fin 1) := ⊥
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let I : Finset (Fin 1) := {0}
    (∀ v, 0 ≤ w v) ∧ G.IsIndepSet (I : Set (Fin 1)) ∧ 0 < vertexSetWeight w I ∧
      ¬ ∃ I' : Finset (Fin 1), I' ⊆ I ∧
        I'.card ≤ Nat.ceil (((1 / 2 : ℝ)⁻¹) * Real.log (Fintype.card (Fin 1) : ℝ)) ∧
        ∀ v : Fin 1, IsGammaHeavy G w (1 / 2) I v → ∃ u ∈ I', v = u ∨ G.Adj u v := by
  refine ⟨fun _ ↦ by norm_num, by simp, by simp [vertexSetWeight_singleton], ?_⟩
  rintro ⟨I', _, hcard, hcov⟩
  have hceil : Nat.ceil (((1 / 2 : ℝ)⁻¹) * Real.log (Fintype.card (Fin 1) : ℝ)) = 0 := by
    simp
  rw [hceil, Nat.le_zero, Finset.card_eq_zero] at hcard
  have h0 : IsGammaHeavy (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ 1) (1 / 2) {0} 0 := by
    rw [isGammaHeavy_iff, closedNbhdWeight_eq_sum]
    simp [vertexSetWeight_singleton]
    norm_num
  obtain ⟨u, hu, _⟩ := hcov 0 h0
  simp [hcard] at hu

/-- Size bound for `lem:delete-heavy`: equals `⌈γ⁻¹ · ln n⌉` for all `n ≥ 2` and `1` for
`n ≤ 1`. -/
noncomputable def heavyCoverBound (n : ℕ) (γ : ℝ) : ℕ :=
  if n ≤ 1 then 1 else Nat.ceil (γ⁻¹ * Real.log (n : ℝ))

/-- `heavyCoverBound n γ` equals `1` when `n ≤ 1`. -/
theorem heavyCoverBound_of_le_one {n : ℕ} (hn : n ≤ 1) (γ : ℝ) :
    heavyCoverBound n γ = 1 := by
  simp [heavyCoverBound, hn]

/-- `heavyCoverBound n γ` equals `⌈γ⁻¹ · ln n⌉` when `2 ≤ n`. -/
theorem heavyCoverBound_of_two_le {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    heavyCoverBound n γ = Nat.ceil (γ⁻¹ * Real.log (n : ℝ)) := by
  have h : ¬ n ≤ 1 := by omega
  simp [heavyCoverBound, h]

/-- Monotonicity of `heavyCoverBound` in the vertex count. -/
theorem heavyCoverBound_mono {m n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hmn : m ≤ n) :
    heavyCoverBound m γ ≤ heavyCoverBound n γ := by
  unfold heavyCoverBound
  split_ifs with hm hn hn
  · exact le_rfl
  · exact Nat.ceil_pos.mpr (mul_pos (inv_pos.mpr hγ0)
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))))
  · omega
  · refine Nat.ceil_mono ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hγ0))
    exact Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmn)

/-- Upper bound on `heavyCoverBound n γ` in terms of `Nat.log 2 (n + 2)`. -/
theorem heavyCoverBound_le_natLog2 (n : ℕ) {γ : ℝ} (hγ0 : 0 < γ) :
    heavyCoverBound n γ ≤ Nat.ceil γ⁻¹ * (Nat.log 2 (n + 2) + 1) + 1 := by
  unfold heavyCoverBound
  split_ifs with hn
  · omega
  · have hlt_pow : n < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      lt_of_lt_of_le (by omega) (Nat.lt_pow_succ_log_self (by omega) (n + 2)).le
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_le : Real.log (n : ℝ) ≤ ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) := by
      rw [Real.log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega))]
      calc (n : ℝ) ≤ ((2 ^ (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt_pow
        _ = (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by push_cast; rfl
        _ ≤ (Real.exp 1) ^ (Nat.log 2 (n + 2) + 1) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hmul : γ⁻¹ * Real.log (n : ℝ) ≤
        ((Nat.ceil γ⁻¹ * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul (Nat.le_ceil γ⁻¹) hlog_le hlog_nn (by positivity)
    exact (Nat.ceil_le.mpr hmul).trans (Nat.le_succ _)

/-- Step-counted enumeration of all subsets of `verts` of cardinality at most `k`. -/
def timedSubsetsUpTo [DecidableEq V] : List V → ℕ → TimeM ℕ (List (Finset V))
  | [], _ => ⟨[∅], 1⟩
  | _, 0 => ⟨[∅], 1⟩
  | v :: vs, k + 1 =>
    charge 1 <|
      seqM (timedSubsetsUpTo vs (k + 1)) fun without_v ↦
        seqM (timedSubsetsUpTo vs k) fun small ↦
          seqM (timedMap (fun S ↦ ⟨insert v S, 1⟩) small) fun with_v ↦
            ⟨without_v ++ with_v, with_v.length + 1⟩

/-- Every subset produced by `timedSubsetsUpTo` has size at most `k`. -/
theorem timedSubsetsUpTo_card_le [DecidableEq V] (verts : List V) (k : ℕ) :
    ∀ S ∈ (timedSubsetsUpTo verts k).ret, S.card ≤ k := by
  induction verts generalizing k with
  | nil =>
    intro S hS
    simp only [timedSubsetsUpTo, List.mem_singleton] at hS
    subst hS; simp
  | cons v vs ih =>
    cases k with
    | zero =>
      intro S hS
      simp only [timedSubsetsUpTo, List.mem_singleton] at hS
      subst hS; simp
    | succ k =>
      intro S hS
      simp only [timedSubsetsUpTo, charge_ret, seqM_ret, timedMap_ret, List.mem_append,
        List.mem_map] at hS
      rcases hS with h1 | ⟨T, hT, rfl⟩
      · exact ih (k + 1) S h1
      · exact (Finset.card_insert_le v T).trans (Nat.succ_le_succ (ih k T hT))

/-- Every subset of `verts.toFinset` of size at most `k` appears in `timedSubsetsUpTo verts k`. -/
theorem mem_timedSubsetsUpTo [DecidableEq V] (verts : List V) (k : ℕ) :
    ∀ S : Finset V, S ⊆ verts.toFinset → S.card ≤ k → S ∈ (timedSubsetsUpTo verts k).ret := by
  induction verts generalizing k with
  | nil =>
    intro S hsub _
    have : S = ∅ := Finset.subset_empty.mp (by simpa using hsub)
    subst this; simp [timedSubsetsUpTo]
  | cons v vs ih =>
    intro S hsub hcard
    cases k with
    | zero =>
      have : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst this; simp [timedSubsetsUpTo]
    | succ k =>
      simp only [timedSubsetsUpTo, charge_ret, seqM_ret, timedMap_ret, List.mem_append,
        List.mem_map]
      by_cases hv : v ∈ S
      · right
        refine ⟨S.erase v, ih k (S.erase v) ?_ ?_, Finset.insert_erase hv⟩
        · intro x hx
          have hmem := hsub (Finset.mem_of_mem_erase hx)
          simp only [List.toFinset_cons, Finset.mem_insert] at hmem
          rcases hmem with rfl | hrest
          · exact absurd rfl (Finset.ne_of_mem_erase hx)
          · exact hrest
        · have := Finset.card_erase_of_mem hv; omega
      · left
        refine ih (k + 1) S ?_ hcard
        intro x hx
        have hmem := hsub hx
        simp only [List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with rfl | hrest
        · exact (hv hx).elim
        · exact hrest

/-- Length of `timedSubsetsUpTo verts k` is at most `(verts.length + 1) ^ k`. -/
theorem timedSubsetsUpTo_length_le [DecidableEq V] (verts : List V) (k : ℕ) :
    (timedSubsetsUpTo verts k).ret.length ≤ (verts.length + 1) ^ k := by
  induction verts generalizing k with
  | nil => simp [timedSubsetsUpTo]
  | cons v vs ih =>
    cases k with
    | zero => simp [timedSubsetsUpTo]
    | succ k =>
      simp only [timedSubsetsUpTo, charge_ret, seqM_ret, timedMap_ret, List.length_append,
        List.length_map, List.length_cons]
      have h1 := ih (k + 1)
      have h2 := ih k
      have hbin : (vs.length + 1) ^ (k + 1) + (vs.length + 1) ^ k ≤ (vs.length + 2) ^ (k + 1) := by
        calc
          (vs.length + 1) ^ (k + 1) + (vs.length + 1) ^ k
            = (vs.length + 2) * (vs.length + 1) ^ k := by rw [pow_succ']; ring
          _ ≤ (vs.length + 2) * (vs.length + 2) ^ k :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) k)
          _ = (vs.length + 2) ^ (k + 1) := (pow_succ' _ _).symm
      rw [show vs.length + 1 + 1 = vs.length + 2 by omega]
      omega

/-- Time bound for `timedSubsetsUpTo`: `≤ 6 * (verts.length + 1) ^ (k + 1)`. -/
theorem timedSubsetsUpTo_time_le [DecidableEq V] (verts : List V) (k : ℕ) :
    (timedSubsetsUpTo verts k).time ≤ 6 * (verts.length + 1) ^ (k + 1) := by
  induction verts generalizing k with
  | nil => simp [timedSubsetsUpTo]
  | cons v vs ih =>
    cases k with
    | zero => simp [timedSubsetsUpTo]; omega
    | succ k =>
      simp only [timedSubsetsUpTo, charge_time, seqM_time, List.length_cons]
      have h1 : (timedSubsetsUpTo vs (k + 1)).time ≤ 6 * (vs.length + 1) ^ (k + 2) := ih (k + 1)
      have h2 := ih k
      have hmap := timedMap_time_le (fun S ↦ ⟨insert v S, 1⟩) (timedSubsetsUpTo vs k).ret
        (B := 1) (fun _ _ ↦ le_rfl)
      have hlen := timedSubsetsUpTo_length_le vs k
      have hmap_len : (timedMap (fun S ↦ ⟨insert v S, 1⟩) (timedSubsetsUpTo vs k).ret).ret.length =
          (timedSubsetsUpTo vs k).ret.length := by simp [timedMap_ret]
      have hpow0 : (vs.length + 1) ^ k ≤ (vs.length + 1) ^ (k + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ k)
      have hpow2 : 1 ≤ (vs.length + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hsq : (vs.length + 2) ^ (k + 2) ≥
          (vs.length + 1) ^ (k + 2) + (k + 2) * (vs.length + 1) ^ (k + 1) := by
        clear h1 h2 hmap hlen hmap_len hpow0 hpow2
        induction k with
        | zero =>
          have : (vs.length + 2) ^ 2 = (vs.length + 1) ^ 2 + 2 * (vs.length + 1) + 1 := by ring
          simpa using this.ge.trans' (by omega)
        | succ k' ihk =>
          have hstep : (vs.length + 2) ^ (k' + 3) =
              (vs.length + 1) * (vs.length + 2) ^ (k' + 2) + (vs.length + 2) ^ (k' + 2) := by
            rw [pow_succ']; ring
          have hge1 : (vs.length + 1) * (vs.length + 2) ^ (k' + 2) ≥
              (vs.length + 1) * ((vs.length + 1) ^ (k' + 2) +
                (k' + 2) * (vs.length + 1) ^ (k' + 1)) :=
            Nat.mul_le_mul_left _ ihk
          have hge2 : (vs.length + 2) ^ (k' + 2) ≥ (vs.length + 1) ^ (k' + 2) :=
            Nat.pow_le_pow_left (Nat.le_succ _) _
          have hrw : (vs.length + 1) * ((vs.length + 1) ^ (k' + 2) +
              (k' + 2) * (vs.length + 1) ^ (k' + 1)) + (vs.length + 1) ^ (k' + 2) =
              (vs.length + 1) ^ (k' + 3) + (k' + 3) * (vs.length + 1) ^ (k' + 2) := by
            have : (vs.length + 1) ^ (k' + 3) = (vs.length + 1) * (vs.length + 1) ^ (k' + 2) :=
              pow_succ' _ _
            have : (vs.length + 1) ^ (k' + 2) = (vs.length + 1) * (vs.length + 1) ^ (k' + 1) :=
              pow_succ' _ _
            nlinarith
          change (vs.length + 1) ^ (k' + 3) + (k' + 3) * (vs.length + 1) ^ (k' + 2) ≤
            (vs.length + 2) ^ (k' + 3)
          omega
      rw [show vs.length + 1 + 1 = vs.length + 2 by omega, show k + 1 + 1 = k + 2 by omega]
      nlinarith

/-- Double-counting greedy hitting set: if `I` is a finset with `w(I) > 0` and `γ ∈ (0, 1)`, then
there exists `I' ⊆ I` of cardinality at most `heavyCoverBound |V| γ` whose closed neighborhood
contains every `γ`-heavy vertex with respect to `I`. -/
theorem exists_small_heavy_cover [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {I : Finset V} (hI_pos : 0 < vertexSetWeight w I) :
    ∃ I' : Finset V, I' ⊆ I ∧ I'.card ≤ heavyCoverBound (Fintype.card V) γ ∧
      ∀ v : V, IsGammaHeavy G w γ I v → ∃ u ∈ I', v = u ∨ G.Adj u v := by
  classical
  let H₀ : Finset V := Finset.univ.filter fun v ↦ IsGammaHeavy G w γ I v
  have hstep : ∀ (H : Finset V), H ⊆ H₀ → H.Nonempty →
      ∃ u ∈ I, (((H.filter fun v ↦ ¬ (v = u ∨ G.Adj u v)).card : ℝ) ≤ (1 - γ) * (H.card : ℝ)) := by
    intro H hHsub hHne
    have hdc : ∑ v ∈ H, closedNbhdWeight G w I v =
        ∑ u ∈ I, w u * ((H.filter fun v ↦ v = u ∨ G.Adj u v).card : ℝ) := by
      have h1 : ∀ v ∈ H, closedNbhdWeight G w I v =
          ∑ u ∈ I, if u = v ∨ G.Adj v u then w u else 0 :=
        fun v _ ↦ closedNbhdWeight_eq_sum w I v
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsym : ∀ v ∈ H, (if u = v ∨ G.Adj v u then w u else 0) =
          (if v = u ∨ G.Adj u v then w u else 0) := fun v _ ↦ by
        congr 1
        exact propext ⟨fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun a ↦ Or.inr a.symm),
          fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun a ↦ Or.inr a.symm)⟩
      rw [Finset.sum_congr rfl hsym, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hlb : (H.card : ℝ) * (γ * vertexSetWeight w I) ≤ ∑ v ∈ H, closedNbhdWeight G w I v := by
      calc
        (H.card : ℝ) * (γ * vertexSetWeight w I)
          = ∑ _v ∈ H, γ * vertexSetWeight w I := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ H, closedNbhdWeight G w I v :=
            Finset.sum_le_sum fun v hv ↦ (isGammaHeavy_iff.mp (Finset.mem_filter.mp (hHsub hv)).2)
    have hex : ∃ u ∈ I, γ * (H.card : ℝ) ≤ ((H.filter fun v ↦ v = u ∨ G.Adj u v).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ u ∈ I, w u * ((H.filter fun v ↦ v = u ∨ G.Adj u v).card : ℝ) <
          ∑ u ∈ I, w u * (γ * (H.card : ℝ)) := by
        obtain ⟨u₀, hu₀, hwu₀⟩ : ∃ u ∈ I, 0 < w u := by
          by_contra hnone
          push Not at hnone
          have hle0 : vertexSetWeight w I ≤ 0 :=
            Finset.sum_nonpos fun u hu ↦ hnone u hu
          linarith
        exact Finset.sum_lt_sum (fun u hu ↦ mul_le_mul_of_nonneg_left (le_of_lt (hall u hu)) (hw u))
          ⟨u₀, hu₀, mul_lt_mul_of_pos_left (hall u₀ hu₀) hwu₀⟩
      have hsum_rhs : ∑ u ∈ I, w u * (γ * (H.card : ℝ)) =
          (H.card : ℝ) * (γ * vertexSetWeight w I) := by
        rw [sum_mul_eq_vertexSetWeight_mul]
        ring
      linarith
    obtain ⟨u, huI, hu_hit⟩ := hex
    refine ⟨u, huI, ?_⟩
    have hpart : (H.filter fun v ↦ v = u ∨ G.Adj u v).card +
        (H.filter fun v ↦ ¬ (v = u ∨ G.Adj u v)).card = H.card :=
      Finset.card_filter_add_card_filter_not _
    have hpartR : ((H.filter fun v ↦ v = u ∨ G.Adj u v).card : ℝ) +
        ((H.filter fun v ↦ ¬ (v = u ∨ G.Adj u v)).card : ℝ) = (H.card : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hiter : ∀ k : ℕ, ∃ I' : Finset V, I' ⊆ I ∧ I'.card ≤ k ∧
      (((H₀.filter fun v ↦ ∀ u ∈ I', ¬ (v = u ∨ G.Adj u v)).card : ℝ) ≤
        (1 - γ) ^ k * (H₀.card : ℝ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨∅, Finset.empty_subset I, le_rfl, ?_⟩
      simp
    | succ k ih =>
      obtain ⟨I', hsub, hcard, hrem⟩ := ih
      let H := H₀.filter fun v ↦ ∀ u ∈ I', ¬ (v = u ∨ G.Adj u v)
      by_cases hH : H.Nonempty
      · obtain ⟨u, huI, hcut⟩ := hstep H (Finset.filter_subset _ H₀) hH
        refine ⟨insert u I', Finset.insert_subset huI hsub,
          (Finset.card_insert_le u I').trans (Nat.succ_le_succ hcard), ?_⟩
        have hfilt : (H₀.filter fun v ↦ ∀ x ∈ insert u I', ¬ (v = x ∨ G.Adj x v)) =
            H.filter fun v ↦ ¬ (v = u ∨ G.Adj u v) := by
          ext v
          simp only [H, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
          tauto
        rw [hfilt]
        calc
          ((H.filter fun v ↦ ¬ (v = u ∨ G.Adj u v)).card : ℝ)
            ≤ (1 - γ) * (H.card : ℝ) := hcut
          _ ≤ (1 - γ) * ((1 - γ) ^ k * (H₀.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hrem (by linarith)
          _ = (1 - γ) ^ (k + 1) * (H₀.card : ℝ) := by rw [pow_succ']; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hH
        refine ⟨I', hsub, hcard.trans (Nat.le_succ k), ?_⟩
        have hzero : ((H₀.filter fun v ↦ ∀ u ∈ I', ¬ (v = u ∨ G.Adj u v)).card : ℝ) = 0 := by
          change (H.card : ℝ) = 0; rw [hH]; simp
        rw [hzero]
        exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  let K := heavyCoverBound (Fintype.card V) γ
  obtain ⟨I', hsub, hcard, hrem⟩ := hiter K
  refine ⟨I', hsub, hcard, fun v hv ↦ ?_⟩
  by_contra huncov
  push Not at huncov
  have hmem_rem : v ∈ H₀.filter fun z ↦ ∀ u ∈ I', ¬ (z = u ∨ G.Adj u z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩,
      fun u hu ↦ by have := huncov u hu; tauto⟩
  have hcard_ge1 : (1 : ℝ) ≤ ((H₀.filter fun z ↦ ∀ u ∈ I', ¬ (z = u ∨ G.Adj u z)).card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨v, hmem_rem⟩
  by_cases hn1 : Fintype.card V ≤ 1
  · have hK : K = 1 := by simp [K, heavyCoverBound, hn1]
    have hH₀_le1 : (H₀.card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_univ H₀).trans hn1
    have h1 : (1 : ℝ) ≤ (1 - γ) ^ 1 * 1 := by
      calc
        (1 : ℝ) ≤ ((H₀.filter fun z ↦ ∀ u ∈ I', ¬ (z = u ∨ G.Adj u z)).card : ℝ) := hcard_ge1
        _ ≤ (1 - γ) ^ K * (H₀.card : ℝ) := hrem
        _ = (1 - γ) ^ 1 * (H₀.card : ℝ) := by rw [hK]
        _ ≤ (1 - γ) ^ 1 * 1 := mul_le_mul_of_nonneg_left hH₀_le1 (by linarith)
    simp at h1; linarith
  · have hK : K = Nat.ceil (γ⁻¹ * Real.log (Fintype.card V : ℝ)) := by
      simp [K, heavyCoverBound, hn1]
    have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < Fintype.card V by omega))
    have hprod_pos : 0 < γ⁻¹ * Real.log (Fintype.card V : ℝ) :=
      mul_pos (inv_pos.mpr hγ0) hlog_pos
    have hK_pos : 0 < K := by rw [hK]; exact Nat.ceil_pos.mpr hprod_pos
    have hlt_exp : 1 - γ < Real.exp (-γ) := by
      have := Real.add_one_lt_exp (show -γ ≠ 0 by linarith)
      linarith
    have hpow_lt : (1 - γ) ^ K < (Real.exp (-γ)) ^ K :=
      pow_lt_pow_left₀ hlt_exp (by linarith) (Nat.pos_iff_ne_zero.mp hK_pos)
    have hexp_le : (Real.exp (-γ)) ^ K ≤ (Fintype.card V : ℝ)⁻¹ := by
      rw [← Real.exp_nat_mul]
      have hceil : γ⁻¹ * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ) := by
        rw [hK]; exact Nat.le_ceil _
      have hlog_le : Real.log (Fintype.card V : ℝ) ≤ (K : ℝ) * γ := by
        have := mul_le_mul_of_nonneg_right hceil (le_of_lt hγ0)
        rwa [mul_comm (γ⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hγ0), mul_one] at this
      have hneg : (K : ℝ) * (-γ) ≤ -Real.log (Fintype.card V : ℝ) := by linarith
      calc
        Real.exp ((K : ℝ) * (-γ)) ≤ Real.exp (-Real.log (Fintype.card V : ℝ)) :=
          Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log (Fintype.card V : ℝ)))⁻¹ := Real.exp_neg _
        _ = (Fintype.card V : ℝ)⁻¹ := by
          rw [Real.exp_log (by exact_mod_cast (show 0 < Fintype.card V by omega))]
    have hH₀_le : (H₀.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ H₀
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card V by omega)
    have hstrict : (1 - γ) ^ K * (H₀.card : ℝ) < 1 := by
      calc
        (1 - γ) ^ K * (H₀.card : ℝ)
          ≤ (1 - γ) ^ K * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_left hH₀_le (pow_nonneg (by linarith) _)
        _ < (Real.exp (-γ)) ^ K * (Fintype.card V : ℝ) :=
            mul_lt_mul_of_pos_right hpow_lt hn_pos
        _ ≤ (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_le (le_of_lt hn_pos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hn_pos)
    linarith

/-- Step-counted check whether a finset `S` is an independent set in `G`. -/
def timedCheckIndep [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    TimeM ℕ Bool :=
  charge (S.card * S.card + 1) ⟨decide (G.IsIndepSet (S : Set V)), 0⟩

/-- Step-counted enumeration of all independent sets of size at most `k` (`lem:delete-heavy`). -/
def enumerateHeavyCover [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) (k : ℕ) : TimeM ℕ (List (Finset V)) :=
  charge 1 <|
    seqM (timedSubsetsUpTo rep.verts k) fun subs ↦
      timedFilter (timedCheckIndep G) subs

/-- The empty independent set always belongs to `(enumerateHeavyCover rep k).ret`. -/
theorem empty_mem_enumerateHeavyCover [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (k : ℕ) :
    (∅ : Finset V) ∈ (enumerateHeavyCover rep k).ret := by
  simp only [enumerateHeavyCover, charge_ret, seqM_ret, timedFilter_ret, List.mem_filter,
    timedCheckIndep, decide_eq_true_eq]
  exact ⟨mem_timedSubsetsUpTo rep.verts k ∅ (fun v hv ↦ by simp at hv) (by simp),
    by simp [SimpleGraph.IsIndepSet]⟩

/-- **Lemma 2 (`lem:delete-heavy`, `main.tex:416-420`, repaired for `w(I) > 0` and `n = 1`)**:
Enumerates a family `ℐ'` of independent sets in `G`, each of size at most
`K = heavyCoverBound |V(G)| γ` (`= ⌈γ⁻¹ ln n⌉` for `n ≥ 2`), with family size at most
`(n + 1) ^ K` and running time at most `10 * (K + 1)^2 * (n + 1)^(K + 1)` (`= n ^ O(log n / γ)`),
such that for every independent set `I` with `0 < w(I)`, there exists `I' ∈ ℐ'` with `I' ⊆ I` and
every `γ`-heavy vertex with respect to `I` belonging to `N_G[I']`. -/
theorem lemma_delete_heavy [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let K := heavyCoverBound (Fintype.card V) γ
    let res := enumerateHeavyCover rep K
    res.ret.length ≤ (Fintype.card V + 1) ^ K ∧
    res.time ≤ 10 * (K + 1) ^ 2 * (Fintype.card V + 1) ^ (K + 1) ∧
    (∀ I' ∈ res.ret, G.IsIndepSet (I' : Set V) ∧ I'.card ≤ K) ∧
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → 0 < vertexSetWeight w I →
      ∃ I' ∈ res.ret, I' ⊆ I ∧
        ∀ v : V, IsGammaHeavy G w γ I v → ∃ u ∈ I', v = u ∨ G.Adj u v) := by
  set K := heavyCoverBound (Fintype.card V) γ
  have hlen := timedSubsetsUpTo_length_le rep.verts K
  have htime := timedSubsetsUpTo_time_le rep.verts K
  rw [rep.verts_length] at hlen htime
  have hft := timedFilter_time_le (timedCheckIndep G) (timedSubsetsUpTo rep.verts K).ret
    (B := K * K + 1) (fun S hS ↦ by
      simp only [timedCheckIndep, charge_time, add_zero]
      have hc := timedSubsetsUpTo_card_le rep.verts K S hS
      nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [enumerateHeavyCover, charge_ret, seqM_ret, timedFilter_ret]
    exact (List.length_filter_le _ _).trans hlen
  · simp only [enumerateHeavyCover, charge_time, seqM_time]
    have h1 : (timedSubsetsUpTo rep.verts K).ret.length ≤ (Fintype.card V + 1) ^ (K + 1) :=
      hlen.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ K))
    have h2 : 1 ≤ (Fintype.card V + 1) ^ (K + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  · intro I' hI'
    simp only [enumerateHeavyCover, charge_ret, seqM_ret, timedFilter_ret, List.mem_filter,
      timedCheckIndep, decide_eq_true_eq] at hI'
    exact ⟨hI'.2, timedSubsetsUpTo_card_le rep.verts K I' hI'.1⟩
  · intro I hI hIpos
    obtain ⟨I', hsub, hcard, hcov⟩ := exists_small_heavy_cover (G := G) hw hγ0 hγ1 hIpos
    refine ⟨I', ?_, hsub, hcov⟩
    simp only [enumerateHeavyCover, charge_ret, seqM_ret, timedFilter_ret, List.mem_filter,
      timedCheckIndep, decide_eq_true_eq]
    refine ⟨mem_timedSubsetsUpTo rep.verts K I' (fun v _ ↦ List.mem_toFinset.mpr (rep.mem_verts v))
      hcard, ?_⟩
    exact hI.mono (Finset.coe_subset.mpr hsub)

end DeleteHeavy

end Papers.arxiv_2602_18317

end
