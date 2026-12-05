module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuwei Xie, "A Linear-Time Residue Bound for
   a One-Dimensional (L,V,W) Block-Cover Problem, and a Sharp Heavy-Base Threshold for its
   Exactness", arXiv:2607.23460, https://arxiv.org/abs/2607.23460. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23460.DynamicProgram
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Heavy-Base Exactness (Lemma 6 and Theorem 1) and Sharp Side-Condition Counterexamples

This module formalizes Section 5.2 of `arXiv:2607.23460`: the triangular mod-`V` lift,
cyclic-shift optimality bounds and Lemma 6 (`lem:B2`), repaired Theorem 1 (`thm:exact`) in all
three complementary regimes (`W ≤ V`, `L ∤ lcm(V, W) / W`, and the general threshold `B'`), and
explicit counterexamples showing why `W ≤ V` (or `L ∤ lcm(V, W) / W` / `B'`) and `L ≤ n` are
necessary.

## Main results

* `Papers.arxiv_2607_23460.exists_horiz_modEq_of_wAssign`,
  `Papers.arxiv_2607_23460.exists_blockCover_of_wAssign`: triangular mod-`V` lifting.
* `Papers.arxiv_2607_23460.optimal_classWCost_bound`,
  `Papers.arxiv_2607_23460.optimal_classWCost_unique_max`,
  `Papers.arxiv_2607_23460.optimal_classWCost_shift_zero`,
  `Papers.arxiv_2607_23460.exists_blockCover_of_heavyBase`: cyclic-shift optimality and
  Lemma 6 (`lem:B2`).
* `Papers.arxiv_2607_23460.exactness_of_W_le_V`,
  `Papers.arxiv_2607_23460.exactness_of_not_dvd`,
  `Papers.arxiv_2607_23460.exactness_of_generalHeavyBase`: repaired Theorem 1 (`thm:exact`).
* `Papers.arxiv_2607_23460.exactness_counterexample_W_gt_V`,
  `Papers.arxiv_2607_23460.exactness_counterexample_n_lt_L`: counterexamples to unrestricted
  Theorem 1 without `W ≤ V` (when `L ∣ lcm(V, W) / W`) or `L ≤ n`.
-/

public section

namespace Papers.arxiv_2607_23460

/-! ### Triangular Mod-`V` Lift from Class-Matched `W`-Block Assignments -/

private def liftHoriz (L V W n : ℕ) (hL : 1 ≤ L) (a f : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i + L ≤ n then
    let prev : ℕ :=
      ∑ j ∈ (Finset.Ico (i + 1 - L) i).attach, liftHoriz L V W n hL a f j.1
    (((a ⟨i, by omega⟩ : ZMod V) - (W : ZMod V) * (f ⟨i, by omega⟩ : ZMod V) -
      (prev : ZMod V))).val
  else 0
termination_by i
decreasing_by
  have hj := j.2
  simp only [Finset.mem_Ico] at hj
  exact hj.2

private theorem liftHoriz_lt {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V) (a f : Fin n → ℕ) (i : ℕ) :
    liftHoriz L V W n hL a f i < V := by
  have : NeZero V := ⟨by omega⟩
  rw [liftHoriz]
  split_ifs
  · exact ZMod.val_lt _
  · omega

private theorem liftHoriz_eq_zero {L V W n : ℕ} (hL : 1 ≤ L) (a f : Fin n → ℕ) {i : ℕ}
    (hi : n < i + L) :
    liftHoriz L V W n hL a f i = 0 := by
  rw [liftHoriz]
  have hnot : ¬ (i + L ≤ n) := by omega
  simp [hnot]

private theorem liftHoriz_modEq_le {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V)
    (a f : Fin n → ℕ) (c : Fin n) (hc : c.1 + L ≤ n) :
    ((horizCover L (fun j : Fin n ↦ liftHoriz L V W n hL a f j.1) c + W * f c : ℕ) : ZMod V) =
      (a c : ZMod V) := by
  have : NeZero V := ⟨by omega⟩
  let t : Fin n → ℕ := fun j ↦ liftHoriz L V W n hL a f j.1
  have hcov_split : horizCover L t c =
      (∑ j ∈ Finset.Ico (c.1 + 1 - L) c.1, liftHoriz L V W n hL a f j) + t c := by
    rw [horizCover_eq_sum]
    set S := Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L)
    have hcS : c ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc, le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hcS, add_comm]
    congr 1
    refine Finset.sum_nbij (fun j : Fin n ↦ j.1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_Ico] at hj ⊢
      have hne : j.1 ≠ c.1 := fun h ↦ hj.1 (Fin.ext h)
      omega
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_Ico] at hx
      refine ⟨⟨x, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ?_, by omega, by omega, by omega⟩
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    · intro _ _
      rfl
  have htc : (t c : ZMod V) =
      (a c : ZMod V) - (W : ZMod V) * (f c : ZMod V) -
        ((∑ j ∈ Finset.Ico (c.1 + 1 - L) c.1, liftHoriz L V W n hL a f j : ℕ) : ZMod V) := by
    dsimp only [t]
    rw [liftHoriz]
    simp only [hc, ↓reduceDIte]
    rw [ZMod.natCast_zmod_val]
    have hattach :
        ∑ j ∈ (Finset.Ico (c.1 + 1 - L) c.1).attach, liftHoriz L V W n hL a f j.1 =
          ∑ j ∈ Finset.Ico (c.1 + 1 - L) c.1, liftHoriz L V W n hL a f j :=
      Finset.sum_attach _ _
    rw [hattach]
  rw [hcov_split, Nat.cast_add, Nat.cast_add, Nat.cast_mul, htc]
  ring

/-- Given a residue target `τ : ZMod V` and column-wise `W`-block assignment `f : Fin n → ℕ`
matching every class sum `Σ_r - τ = W * ∑_{c ≡ r} f_c` in `ZMod V`, the triangular mod-`V`
recurrence produces reduced horizontal counts `t_j < V` matching `T_c + W * f_c = a_c` in
`ZMod V` at **every** column `c : Fin n`. -/
theorem exists_horiz_modEq_of_wAssign {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V) (hn : L ≤ n)
    {a f : Fin n → ℕ} {τ : ZMod V}
    (hmatch : ∀ r : Fin L,
      (classSum L a r : ZMod V) - τ = (W : ZMod V) * (classSum L f r : ZMod V)) :
    ∃ t : Fin n → ℕ,
      (∀ j : Fin n, t j < V) ∧
      (∀ j : Fin n, n < j.1 + L → t j = 0) ∧
      (∀ c : Fin n, ((horizCover L t c + W * f c : ℕ) : ZMod V) = (a c : ZMod V)) := by
  let t : Fin n → ℕ := fun j ↦ liftHoriz L V W n hL a f j.1
  have ht_lt : ∀ j : Fin n, t j < V := fun j ↦ liftHoriz_lt hL hV a f j.1
  have ht_supp : ∀ j : Fin n, n < j.1 + L → t j = 0 := fun j hj ↦ liftHoriz_eq_zero hL a f hj
  have hle_mod : ∀ c : Fin n, c.1 + L ≤ n →
      ((horizCover L t c + W * f c : ℕ) : ZMod V) = (a c : ZMod V) :=
    fun c hc ↦ liftHoriz_modEq_le hL hV a f c hc
  -- Step 1: Total horizontal sum equals τ in ZMod V via class r₀ = (n - L) % L
  let r₀ : Fin L := ⟨(n - L) % L, Nat.mod_lt _ (by omega)⟩
  have hr₀_all : ∀ j : Fin n, j.1 % L = r₀.1 → j.1 + L ≤ n := by
    intro j hj
    by_contra hgt
    have heq : j.1 = n - L := eq_of_mod_eq_of_dist_lt hj (by omega) (by omega)
    omega
  have hT_eq_tau : ((∑ j : Fin n, t j : ℕ) : ZMod V) = τ := by
    have hsum :
        ((∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r₀.1),
            (horizCover L t c + W * f c) : ℕ) : ZMod V) =
          (classSum L a r₀ : ZMod V) := by
      rw [classSum_eq_sum, zmod_cast_sum, zmod_cast_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact hle_mod c (hr₀_all c hc)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, class_horizCover_sum hL ht_supp r₀] at hsum
    have hcls := hmatch r₀
    rw [classSum_eq_sum (a := f)] at hcls
    rw [Nat.cast_add, Nat.cast_mul] at hsum
    linear_combination hsum + hcls
  -- Step 2: Remaining tail columns c with n < c + L match by subtracting earlier class members
  refine ⟨t, ht_lt, ht_supp, fun c ↦ ?_⟩
  by_cases hc : c.1 + L ≤ n
  · exact hle_mod c hc
  · let r : Fin L := ⟨c.1 % L, Nat.mod_lt _ (by omega)⟩
    set S := Finset.univ.filter (fun j : Fin n ↦ j.1 % L = r.1)
    have hcS : c ∈ S := by
      simp [S, r]
    have hother : ∀ j ∈ S.erase c, j.1 + L ≤ n := by
      intro j hj
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : j.1 ≠ c.1 := fun h ↦ hj.1 (Fin.ext h)
      by_contra hgt
      exact hne (eq_of_mod_eq_of_dist_lt hj.2 (by omega) (by omega))
    have hfull :
        ((∑ j ∈ S, (horizCover L t j + W * f j) : ℕ) : ZMod V) =
          (classSum L a r : ZMod V) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, class_horizCover_sum hL ht_supp r]
      have hcls := hmatch r
      rw [classSum_eq_sum (a := f)] at hcls
      rw [Nat.cast_add, Nat.cast_mul, hT_eq_tau]
      linear_combination -hcls
    have hsplit1 :
        ((∑ j ∈ S, (horizCover L t j + W * f j) : ℕ) : ZMod V) =
          ((horizCover L t c + W * f c : ℕ) : ZMod V) +
            ∑ j ∈ S.erase c, ((horizCover L t j + W * f j : ℕ) : ZMod V) := by
      rw [← Finset.add_sum_erase _ _ hcS, Nat.cast_add, zmod_cast_sum]
    have hsplit2 :
        (classSum L a r : ZMod V) =
          (a c : ZMod V) + ∑ j ∈ S.erase c, (a j : ZMod V) := by
      rw [classSum_eq_sum, ← Finset.add_sum_erase _ _ hcS, Nat.cast_add, zmod_cast_sum]
    have herase_eq :
        ∑ j ∈ S.erase c, ((horizCover L t j + W * f j : ℕ) : ZMod V) =
          ∑ j ∈ S.erase c, (a j : ZMod V) :=
      Finset.sum_congr rfl fun j hj ↦ hle_mod j (hother j hj)
    rw [hsplit1, hsplit2, herase_eq] at hfull
    exact add_right_cancel hfull

/-- Master assembly lemma: any class-matched `W`-block assignment `f` obeying the per-column
reserve `(coverCount L n c - 1) * (V - 1) + W * f c ≤ a c` lifts to a feasible `BlockCover`
with total `W`-block count `∑ c, f c`. -/
theorem exists_blockCover_of_wAssign {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V) (hn : L ≤ n)
    {a f : Fin n → ℕ} {τ : ZMod V}
    (hmatch : ∀ r : Fin L,
      (classSum L a r : ZMod V) - τ = (W : ZMod V) * (classSum L f r : ZMod V))
    (hbase : ∀ c : Fin n, (coverCount L n c - 1) * (V - 1) + W * f c ≤ a c) :
    ∃ cov : BlockCover L V W a, cov.wCost = ∑ c : Fin n, f c := by
  obtain ⟨t, ht_lt, ht_supp, ht_mod⟩ := exists_horiz_modEq_of_wAssign hL hV hn hmatch
  have hs : ∀ c : Fin n, ∃ s : ℕ, a c = horizCover L t c + V * s + W * f c := fun c ↦
    horizCover_le_of_modEq hV ht_lt c (one_le_coverCount hL hn c) (f c) (ht_mod c) (hbase c)
  choose s hs using hs
  exact ⟨⟨t, s, f, ht_supp, hs⟩, BlockCover.wCost_eq_sum _⟩

/-! ### Cyclic-Shift Optimality and Lemma 6 (`lem:B2`) -/

private theorem exists_minClassWCost_lt_wPeriod {L V W n : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W)
    {a : Fin n → ℕ} {r : Fin L} {τ : ZMod V} (h : minClassWCost L V W a r τ ≠ ⊤) :
    ∃ F : ℕ, F < wPeriod V W ∧
      (classSum L a r : ZMod V) - τ = (W : ZMod V) * (F : ZMod V) ∧
      (F : ENat) = minClassWCost L V W a r τ := by
  obtain ⟨F, hF_eq, hF_min⟩ := exists_eq_of_minClassWCost_ne_top h
  refine ⟨F, ?_, hF_eq, hF_min⟩
  by_contra hge
  push Not at hge
  set p := wPeriod V W
  have hp1 : 1 ≤ p := wPeriod_pos hV hW
  have hWp : (W : ZMod V) * (p : ZMod V) = 0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_wPeriod V W)
  have hF'_eq : (classSum L a r : ZMod V) - τ = (W : ZMod V) * ((F - p : ℕ) : ZMod V) := by
    rw [hF_eq, Nat.cast_sub hge]
    linear_combination hWp
  have hle : minClassWCost L V W a r τ ≤ ((F - p : ℕ) : ENat) := minClassWCost_le_of_eq hF'_eq
  rw [← hF_min] at hle
  have hFle : F ≤ F - p := Nat.cast_le.1 hle
  omega

private theorem exists_optimal_target {L V W n : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W)
    {a : Fin n → ℕ} (h : classResidueBound L V W a ≠ ⊤) :
    ∃ (τ : ZMod V) (F : Fin L → ℕ),
      (∀ r : Fin L, F r < wPeriod V W) ∧
      (∀ r : Fin L, (classSum L a r : ZMod V) - τ = (W : ZMod V) * (F r : ZMod V)) ∧
      (∀ r : Fin L, (F r : ENat) = minClassWCost L V W a r τ) ∧
      ((∑ r : Fin L, F r : ℕ) : ENat) = classResidueBound L V W a := by
  have : NeZero V := ⟨by omega⟩
  have hmem : classResidueBound L V W a ∈
      Set.range (fun τ : ZMod V ↦ ∑ r : Fin L, minClassWCost L V W a r τ) := by
    rw [classResidueBound_eq_sInf_range]
    exact enat_sInf_mem (Set.range_nonempty _)
  rcases hmem with ⟨τ, hτ⟩
  have hfin : ∀ r : Fin L, minClassWCost L V W a r τ ≠ ⊤ := by
    intro r hr
    apply h
    rw [← hτ]
    exact eq_top_iff.2 (hr ▸ Finset.single_le_sum
      (f := fun cls : Fin L ↦ minClassWCost L V W a cls τ)
      (fun _ _ ↦ bot_le) (Finset.mem_univ r))
  choose F hFlt hFeq hFmin using fun r ↦ exists_minClassWCost_lt_wPeriod hV hW (hfin r)
  refine ⟨τ, F, hFlt, hFeq, hFmin, ?_⟩
  rw [enat_cast_sum, ← hτ]
  exact Finset.sum_congr rfl fun r _ ↦ hFmin r

private def cyclicShift {L : ℕ} (p d : ℕ) (F : Fin L → ℕ) (r : Fin L) : ℕ :=
  (F r + p - d) % p

private theorem cyclic_shift_spec {L V W n : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W)
    {a : Fin n → ℕ} {τ : ZMod V} {F : Fin L → ℕ}
    (hFlt : ∀ r : Fin L, F r < wPeriod V W)
    (hFeq : ∀ r : Fin L, (classSum L a r : ZMod V) - τ = (W : ZMod V) * (F r : ZMod V))
    (hopt : ((∑ r : Fin L, F r : ℕ) : ENat) = classResidueBound L V W a)
    (r₀ : Fin L) :
    let p := wPeriod V W
    let d := F r₀
    let τ' : ZMod V := τ + (W : ZMod V) * (d : ZMod V)
    let F' : Fin L → ℕ := cyclicShift p d F
    (∀ r : Fin L, (classSum L a r : ZMod V) - τ' = (W : ZMod V) * (F' r : ZMod V)) ∧
    F' r₀ = 0 ∧
    (∀ r : Fin L, F' r ≤ F r + p - d) ∧
    (∀ r : Fin L, F' r = if d ≤ F r then F r - d else F r + p - d) ∧
    ∑ r : Fin L, F r ≤ ∑ r : Fin L, F' r := by
  set p := wPeriod V W
  set d := F r₀
  set τ' : ZMod V := τ + (W : ZMod V) * (d : ZMod V)
  set F' : Fin L → ℕ := cyclicShift p d F
  have hp1 : 1 ≤ p := wPeriod_pos hV hW
  have hd_lt : d < p := hFlt r₀
  have hWp : (W : ZMod V) * (p : ZMod V) = 0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_wPeriod V W)
  have hpiece : ∀ r : Fin L, F' r = if d ≤ F r then F r - d else F r + p - d := by
    intro r
    have hr := hFlt r
    dsimp only [F', cyclicShift]
    split_ifs with h
    · have h1 : F r + p - d = (F r - d) + p := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hmatch' : ∀ r : Fin L, (classSum L a r : ZMod V) - τ' = (W : ZMod V) * (F' r : ZMod V) := by
    intro r
    rw [hpiece r]
    split_ifs with h
    · rw [Nat.cast_sub h]
      have h1 := hFeq r
      dsimp only [τ']
      linear_combination h1
    · have h1 := hFeq r
      have hle : d ≤ F r + p := by omega
      rw [Nat.cast_sub hle, Nat.cast_add]
      dsimp only [τ']
      linear_combination h1 - hWp
  have hzero : F' r₀ = 0 := by
    rw [hpiece r₀]
    simp [d]
  have hle : ∀ r : Fin L, F' r ≤ F r + p - d := by
    intro r
    rw [hpiece r]
    split_ifs <;> omega
  have hsum_le : ∑ r : Fin L, F r ≤ ∑ r : Fin L, F' r := by
    have h1 : classResidueBound L V W a ≤ ∑ r : Fin L, minClassWCost L V W a r τ' :=
      classResidueBound_le_sum a τ'
    have h2 : ∑ r : Fin L, minClassWCost L V W a r τ' ≤ ((∑ r : Fin L, F' r : ℕ) : ENat) := by
      rw [enat_cast_sum]
      exact Finset.sum_le_sum fun r _ ↦ minClassWCost_le_of_eq (hmatch' r)
    have h3 : ((∑ r : Fin L, F r : ℕ) : ENat) ≤ ((∑ r : Fin L, F' r : ℕ) : ENat) := by
      rw [hopt]
      exact le_trans h1 h2
    exact Nat.cast_le.1 h3
  exact ⟨hmatch', hzero, hle, hpiece, hsum_le⟩

/-- **Cyclic-shift optimality bound**: at any optimal target `τ` achieving `classResidueBound`,
every class `W`-block count `F_r` satisfies `L * F_r ≤ (L - 1) * wPeriod V W`. -/
theorem optimal_classWCost_bound {L V W n : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W)
    {a : Fin n → ℕ} {τ : ZMod V} {F : Fin L → ℕ}
    (hFlt : ∀ r : Fin L, F r < wPeriod V W)
    (hFeq : ∀ r : Fin L, (classSum L a r : ZMod V) - τ = (W : ZMod V) * (F r : ZMod V))
    (hopt : ((∑ r : Fin L, F r : ℕ) : ENat) = classResidueBound L V W a) (r₀ : Fin L) :
    L * F r₀ ≤ (L - 1) * wPeriod V W := by
  set p := wPeriod V W
  set d := F r₀
  set F' : Fin L → ℕ := cyclicShift p d F
  obtain ⟨_, hzero, hle, _, hsum_le⟩ := cyclic_shift_spec hV hW hFlt hFeq hopt r₀
  change F' r₀ = 0 at hzero
  change ∀ r : Fin L, F' r ≤ F r + p - d at hle
  change ∑ r : Fin L, F r ≤ ∑ r : Fin L, F' r at hsum_le
  have h1 : ∑ r : Fin L, F' r = ∑ r ∈ Finset.univ.erase r₀, F' r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hzero, zero_add]
  have h2 : ∑ r ∈ Finset.univ.erase r₀, F' r ≤ ∑ r ∈ Finset.univ.erase r₀, (F r + p - d) :=
    Finset.sum_le_sum fun r _ ↦ hle r
  have hcard : (Finset.univ.erase r₀ : Finset (Fin L)).card = L - 1 := by
    simp [Finset.card_erase_of_mem]
  have h3 : ∑ r ∈ Finset.univ.erase r₀, (F r + p - d) + (L - 1) * d =
      (∑ r ∈ Finset.univ.erase r₀, F r) + (L - 1) * p := by
    have hadd : ∀ r ∈ Finset.univ.erase r₀, (F r + p - d) + d = F r + p := by
      intro r _
      have := hFlt r₀
      omega
    calc ∑ r ∈ Finset.univ.erase r₀, (F r + p - d) + (L - 1) * d
        = ∑ r ∈ Finset.univ.erase r₀, (F r + p - d) + ∑ _r ∈ Finset.univ.erase r₀, d := by
          rw [Finset.sum_const_nat (fun _ _ ↦ rfl), hcard]
      _ = ∑ r ∈ Finset.univ.erase r₀, ((F r + p - d) + d) := (Finset.sum_add_distrib).symm
      _ = ∑ r ∈ Finset.univ.erase r₀, (F r + p) := Finset.sum_congr rfl hadd
      _ = (∑ r ∈ Finset.univ.erase r₀, F r) + (L - 1) * p := by
          rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), hcard]
  have h4 : ∑ r : Fin L, F r = d + ∑ r ∈ Finset.univ.erase r₀, F r :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ r₀)).symm
  have h5 : L * d = d + (L - 1) * d := by
    have : L = 1 + (L - 1) := by omega
    conv_lhs => rw [this]
    ring
  omega

/-- When `wPeriod V W = L * q`, at most one residue class `r` can attain the extremal value
`F r = (L - 1) * q` at an optimal target `τ`. -/
theorem optimal_classWCost_unique_max {L V W n q : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hpq : wPeriod V W = L * q) {a : Fin n → ℕ} {τ : ZMod V} {F : Fin L → ℕ}
    (hFlt : ∀ r : Fin L, F r < wPeriod V W)
    (hFeq : ∀ r : Fin L, (classSum L a r : ZMod V) - τ = (W : ZMod V) * (F r : ZMod V))
    (hopt : ((∑ r : Fin L, F r : ℕ) : ENat) = classResidueBound L V W a)
    {r₁ r₂ : Fin L} (hr₁ : F r₁ = (L - 1) * q) (hr₂ : F r₂ = (L - 1) * q) :
    r₁ = r₂ := by
  by_contra hne
  set p := wPeriod V W
  set d := F r₁
  set F' : Fin L → ℕ := cyclicShift p d F
  have hp1 : 1 ≤ p := wPeriod_pos hV hW
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hpq; omega
    · exact hpos
  obtain ⟨_, hzero₁, hle, hpiece, hsum_le⟩ := cyclic_shift_spec hV hW hFlt hFeq hopt r₁
  change F' r₁ = 0 at hzero₁
  change ∀ r : Fin L, F' r ≤ F r + p - d at hle
  change ∀ r : Fin L, F' r = if d ≤ F r then F r - d else F r + p - d at hpiece
  change ∑ r : Fin L, F r ≤ ∑ r : Fin L, F' r at hsum_le
  have hzero₂ : F' r₂ = 0 := by
    rw [hpiece r₂]
    have heq : F r₂ = d := hr₂.trans hr₁.symm
    rw [heq]
    simp
  set E := (Finset.univ.erase r₁).erase r₂
  have hr₂_in : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ r₂⟩
  have hcardE : E.card = L - 2 := by
    have h1 : (Finset.univ.erase r₁ : Finset (Fin L)).card = L - 1 := by
      simp [Finset.card_erase_of_mem]
    dsimp only [E]
    rw [Finset.card_erase_of_mem hr₂_in, h1]
    omega
  have hsumF' : ∑ r : Fin L, F' r = ∑ r ∈ E, F' r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁), hzero₁, zero_add,
      ← Finset.add_sum_erase _ _ hr₂_in, hzero₂, zero_add]
  have hsumF : ∑ r : Fin L, F r = d + d + ∑ r ∈ E, F r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
      ← Finset.add_sum_erase _ _ hr₂_in, hr₂, ← hr₁]
    ring
  have hleE : ∑ r ∈ E, F' r ≤ ∑ r ∈ E, (F r + p - d) := Finset.sum_le_sum fun r _ ↦ hle r
  have haddE : ∑ r ∈ E, (F r + p - d) + (L - 2) * d = (∑ r ∈ E, F r) + (L - 2) * p := by
    have hstep : ∀ r ∈ E, (F r + p - d) + d = F r + p := by
      intro r _
      have := hFlt r₁
      omega
    calc ∑ r ∈ E, (F r + p - d) + (L - 2) * d
        = ∑ r ∈ E, (F r + p - d) + ∑ _r ∈ E, d := by
          rw [Finset.sum_const_nat (fun _ _ ↦ rfl), hcardE]
      _ = ∑ r ∈ E, ((F r + p - d) + d) := (Finset.sum_add_distrib).symm
      _ = ∑ r ∈ E, (F r + p) := Finset.sum_congr rfl hstep
      _ = (∑ r ∈ E, F r) + (L - 2) * p := by
          rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), hcardE]
  have hkey : d + d + (L - 2) * d = L * d := by
    have : L = 2 + (L - 2) := by omega
    conv_rhs => rw [this]
    ring
  have hLd : L * d = (L - 1) * p := by
    have : d = (L - 1) * q := hr₁
    rw [this, hpq]
    ring
  have hL2 : (L - 2) * p + p = (L - 1) * p := by
    have : L - 1 = (L - 2) + 1 := by omega
    conv_rhs => rw [this]
    ring
  omega

/-- When `wPeriod V W = L * q` and `F r₀ = (L - 1) * q`, shifting `τ` by `W * F r₀` produces
another optimal target `(τ', F')` with `F' r₀ = 0`. -/
theorem optimal_classWCost_shift_zero {L V W n q : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hpq : wPeriod V W = L * q) {a : Fin n → ℕ} {τ : ZMod V} {F : Fin L → ℕ}
    (hFlt : ∀ r : Fin L, F r < wPeriod V W)
    (hFeq : ∀ r : Fin L, (classSum L a r : ZMod V) - τ = (W : ZMod V) * (F r : ZMod V))
    (hopt : ((∑ r : Fin L, F r : ℕ) : ENat) = classResidueBound L V W a)
    {r₀ : Fin L} (hr₀ : F r₀ = (L - 1) * q) :
    ∃ (τ' : ZMod V) (F' : Fin L → ℕ),
      (∀ r : Fin L, F' r < wPeriod V W) ∧
      (∀ r : Fin L, (classSum L a r : ZMod V) - τ' = (W : ZMod V) * (F' r : ZMod V)) ∧
      ((∑ r : Fin L, F' r : ℕ) : ENat) = classResidueBound L V W a ∧
      F' r₀ = 0 := by
  set p := wPeriod V W
  set d := F r₀
  set τ' : ZMod V := τ + (W : ZMod V) * (d : ZMod V)
  set F' : Fin L → ℕ := cyclicShift p d F
  have hp1 : 1 ≤ p := wPeriod_pos hV hW
  obtain ⟨hmatch', hzero, hle, _, hsum_le⟩ := cyclic_shift_spec hV hW hFlt hFeq hopt r₀
  change ∀ r : Fin L, (classSum L a r : ZMod V) - τ' = (W : ZMod V) * (F' r : ZMod V) at hmatch'
  change F' r₀ = 0 at hzero
  change ∀ r : Fin L, F' r ≤ F r + p - d at hle
  change ∑ r : Fin L, F r ≤ ∑ r : Fin L, F' r at hsum_le
  have h1 : ∑ r : Fin L, F' r = ∑ r ∈ Finset.univ.erase r₀, F' r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hzero, zero_add]
  have h2 : ∑ r ∈ Finset.univ.erase r₀, F' r ≤ ∑ r ∈ Finset.univ.erase r₀, (F r + p - d) :=
    Finset.sum_le_sum fun r _ ↦ hle r
  have hcard : (Finset.univ.erase r₀ : Finset (Fin L)).card = L - 1 := by
    simp [Finset.card_erase_of_mem]
  have h3 : ∑ r ∈ Finset.univ.erase r₀, (F r + p - d) + (L - 1) * d =
      (∑ r ∈ Finset.univ.erase r₀, F r) + (L - 1) * p := by
    have hadd : ∀ r ∈ Finset.univ.erase r₀, (F r + p - d) + d = F r + p := by
      intro r _
      have := hFlt r₀
      omega
    calc ∑ r ∈ Finset.univ.erase r₀, (F r + p - d) + (L - 1) * d
        = ∑ r ∈ Finset.univ.erase r₀, (F r + p - d) + ∑ _r ∈ Finset.univ.erase r₀, d := by
          rw [Finset.sum_const_nat (fun _ _ ↦ rfl), hcard]
      _ = ∑ r ∈ Finset.univ.erase r₀, ((F r + p - d) + d) := (Finset.sum_add_distrib).symm
      _ = ∑ r ∈ Finset.univ.erase r₀, (F r + p) := Finset.sum_congr rfl hadd
      _ = (∑ r ∈ Finset.univ.erase r₀, F r) + (L - 1) * p := by
          rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), hcard]
  have h4 : ∑ r : Fin L, F r = d + ∑ r ∈ Finset.univ.erase r₀, F r :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ r₀)).symm
  have h5 : L * d = d + (L - 1) * d := by
    have : L = 1 + (L - 1) := by omega
    conv_lhs => rw [this]
    ring
  have hLd : L * d = (L - 1) * p := by
    have : d = (L - 1) * q := hr₀
    rw [this, hpq]
    ring
  have hsum_eq : ∑ r : Fin L, F' r = ∑ r : Fin L, F r := by omega
  refine ⟨τ', F', fun r ↦ Nat.mod_lt _ (by omega), hmatch', ?_, hzero⟩
  rw [hsum_eq, hopt]

private theorem classSum_placeFirst {L n : ℕ} (hn : L ≤ n) (F : Fin L → ℕ)
    (r : Fin L) :
    classSum L (fun c : Fin n ↦ if h : c.1 < L then F ⟨c.1, h⟩ else 0) r = F r := by
  rw [classSum_eq_sum]
  let c₀ : Fin n := ⟨r.1, by omega⟩
  have hc₀ : c₀ ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀]
    exact Nat.mod_eq_of_lt r.2
  rw [← Finset.add_sum_erase _ _ hc₀]
  have hval : (if h : c₀.1 < L then F ⟨c₀.1, h⟩ else 0) = F r := by
    simp [c₀, r.2]
  have hrest : ∑ c ∈ (Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1)).erase c₀,
      (if h : c.1 < L then F ⟨c.1, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hnot : ¬ c.1 < L := by
      intro hlt
      have hmod := Nat.mod_eq_of_lt hlt
      rw [hmod] at hc
      exact hc.1 (Fin.ext hc.2)
    simp [hnot]
  rw [hval, hrest, add_zero]

private theorem classSum_splitTwo {L n : ℕ} (hL : 1 ≤ L)
    (F : Fin L → ℕ) (r₀ : Fin L) (hr₀L : r₀.1 + L < n) (a₁ a₂ : ℕ) (hsum : a₁ + a₂ = F r₀) :
    let f : Fin n → ℕ := fun c ↦
      if h : c.1 < L then
        if c.1 = r₀.1 then a₁ else F ⟨c.1, h⟩
      else if c.1 = r₀.1 + L then a₂ else 0
    ∀ r : Fin L, classSum L f r = F r := by
  intro f r
  rw [classSum_eq_sum]
  let c₀ : Fin n := ⟨r.1, by omega⟩
  have hc₀ : c₀ ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀]
    exact Nat.mod_eq_of_lt r.2
  by_cases hrr₀ : r = r₀
  · subst hrr₀
    let c₁ : Fin n := ⟨r.1 + L, hr₀L⟩
    have hne : c₁ ≠ c₀ := by
      intro h
      have := congrArg Fin.val h
      simp [c₀, c₁] at this
      omega
    have hc₁ : c₁ ∈ (Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1)).erase c₀ := by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, c₁]
      exact ⟨hne, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.2]⟩
    rw [← Finset.add_sum_erase _ _ hc₀, ← Finset.add_sum_erase _ _ hc₁]
    have hfc₀ : f c₀ = a₁ := by simp [f, c₀, r.2]
    have hfc₁ : f c₁ = a₂ := by
      have hnot : ¬ c₁.1 < L := by simp [c₁]
      simp [f, c₁, hnot]
    have hrest :
        ∑ c ∈ ((Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1)).erase c₀).erase c₁,
          f c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hnot1 : ¬ c.1 < L := by
        intro hlt
        have hmod := Nat.mod_eq_of_lt hlt
        rw [hmod] at hc
        exact hc.2.1 (Fin.ext hc.2.2)
      have hnot2 : c.1 ≠ r.1 + L := fun h ↦ hc.1 (Fin.ext h)
      simp [f, hnot1, hnot2]
    rw [hfc₀, hfc₁, hrest, add_zero, hsum]
  · rw [← Finset.add_sum_erase _ _ hc₀]
    have hne_val : r.1 ≠ r₀.1 := fun h ↦ hrr₀ (Fin.ext h)
    have hfc₀ : f c₀ = F r := by simp [f, c₀, r.2, hne_val]
    have hrest :
        ∑ c ∈ (Finset.univ.filter (fun c : Fin n ↦ c.1 % L = r.1)).erase c₀, f c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hnot1 : ¬ c.1 < L := by
        intro hlt
        have hmod := Nat.mod_eq_of_lt hlt
        rw [hmod] at hc
        exact hc.1 (Fin.ext hc.2)
      have hnot2 : c.1 ≠ r₀.1 + L := by
        intro heq
        have hmod : (r₀.1 + L) % L = r₀.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r₀.2]
        rw [heq, hmod] at hc
        exact hne_val hc.2.symm
      simp [f, hnot1, hnot2]
    rw [hfc₀, hrest, add_zero]

/-! ### Theorem 1 (`thm:exact`, Exactness Under a Heavy Base) -/

/-- **Theorem 1 (`thm:exact`, general threshold `B'(L, V, W)` for all `W ≥ 1`)**:
for any `L ≥ 2`, `V ≥ 1`, `W ≥ 1`, and `n ≥ L`, if every column satisfies
`a_c ≥ B'(L, V, W) = ⌊(L - 1) * lcm(V, W) / (L * W)⌋ * W + (L - 1) * (V - 1)`,
then Algorithm 1 is exact: `K̂ = K⋆`. -/
theorem exactness_of_generalHeavyBase {L V W n : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hn : L ≤ n) {a : Fin n → ℕ}
    (hbase : HasHeavyBase (generalHeavyBaseThreshold L V W) a) :
    residueBound L V W hn a = optCost L V W a := by
  apply le_antisymm (residueBound_le_optCost (by omega) hV hn a)
  rw [residueBound_eq_classResidueBound (by omega) hV hn a]
  by_cases htop : classResidueBound L V W a = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨τ, F, hFlt, hFeq, _, hopt⟩ := exists_optimal_target hV hW htop
    let f : Fin n → ℕ := fun c ↦ if h : c.1 < L then F ⟨c.1, h⟩ else 0
    have hf_cls : ∀ r : Fin L, classSum L f r = F r := classSum_placeFirst hn F
    have hmatch : ∀ r : Fin L,
        (classSum L a r : ZMod V) - τ = (W : ZMod V) * (classSum L f r : ZMod V) := fun r ↦ by
      rw [hf_cls r]
      exact hFeq r
    have hcol_bound : ∀ c : Fin n, (coverCount L n c - 1) * (V - 1) + W * f c ≤ a c := by
      intro c
      have ha := hbase.le c
      rw [generalHeavyBaseThreshold_eq] at ha
      have hcL : coverCount L n c ≤ L := coverCount_le_L L n c
      have h1 : (coverCount L n c - 1) * (V - 1) ≤ (L - 1) * (V - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hf_le : f c ≤ (L - 1) * wPeriod V W / L := by
        dsimp only [f]
        split_ifs with hlt
        · have hb := optimal_classWCost_bound hL hV hW hFlt hFeq hopt ⟨c.1, hlt⟩
          exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hb)
        · exact Nat.zero_le _
      have h2 : W * f c ≤ ((L - 1) * wPeriod V W / L) * W := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right W hf_le
      omega
    obtain ⟨cov, hcov⟩ := exists_blockCover_of_wAssign (by omega) hV hn hmatch hcol_bound
    calc optCost L V W a ≤ (cov.wCost : ENat) := optCost_le_wCost cov
      _ = ((∑ c : Fin n, f c : ℕ) : ENat) := by rw [hcov]
      _ = ((∑ r : Fin L, F r : ℕ) : ENat) := by
        rw [← sum_classSum_eq (L := L) (by omega) f]
        have hsum : ∑ r : Fin L, classSum L f r = ∑ r : Fin L, F r :=
          Finset.sum_congr rfl fun r _ ↦ hf_cls r
        rw [hsum]
      _ = classResidueBound L V W a := hopt

/-- **Theorem 1 (`thm:exact`, `L ∤ lcm(V, W) / W` regime for all `W ≥ 1`)**:
whenever `L` does not divide `lcm(V, W) / W`, the paper's exact threshold `B(L, V, W)` suffices
for arbitrary `W ≥ 1` (including `W > V`). -/
theorem exactness_of_not_dvd {L V W n : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hnd : ¬ L ∣ wPeriod V W) (hn : L ≤ n) {a : Fin n → ℕ}
    (hbase : HasHeavyBase (heavyBaseThreshold L V W) a) :
    residueBound L V W hn a = optCost L V W a := by
  refine exactness_of_generalHeavyBase hL hV hW hn ?_
  rw [generalHeavyBaseThreshold_eq_of_not_dvd hL hV hW hnd]
  exact hbase

/-- **Lemma 6 (`lem:B2`) & constructive realization under `W ≤ V`**:
when `2 ≤ L`, `1 ≤ W ≤ V`, `L ≤ n`, `HasHeavyBase (heavyBaseThreshold L V W) a`, and
`classResidueBound L V W a ≠ ⊤`, there exists a feasible `BlockCover` attaining
`classResidueBound L V W a`. -/
theorem exists_blockCover_of_heavyBase {L V W n : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hWV : W ≤ V) (hn : L ≤ n) {a : Fin n → ℕ}
    (hbase : HasHeavyBase (heavyBaseThreshold L V W) a)
    (hfin : classResidueBound L V W a ≠ ⊤) :
    ∃ cov : BlockCover L V W a, (cov.wCost : ENat) = classResidueBound L V W a := by
  -- Helper that lifts any optimal (τ, F) whose entries are all ≤ c_val = B₂ / W.
  set p := wPeriod V W with hp_def
  set c_val := p - 1 - p / L
  have hB_eq : heavyBaseThreshold L V W = c_val * W + (L - 1) * (V - 1) :=
    heavyBaseThreshold_eq hL hV hW
  have lift_all_le : ∀ (τ : ZMod V) (F : Fin L → ℕ),
      (∀ r : Fin L, (classSum L a r : ZMod V) - τ = (W : ZMod V) * (F r : ZMod V)) →
      ((∑ r : Fin L, F r : ℕ) : ENat) = classResidueBound L V W a →
      (∀ r : Fin L, F r ≤ c_val) →
      ∃ cov : BlockCover L V W a, (cov.wCost : ENat) = classResidueBound L V W a := by
    intro τ F hFeq hopt hFle
    let f : Fin n → ℕ := fun c ↦ if h : c.1 < L then F ⟨c.1, h⟩ else 0
    have hf_cls : ∀ r : Fin L, classSum L f r = F r := classSum_placeFirst hn F
    have hmatch : ∀ r : Fin L,
        (classSum L a r : ZMod V) - τ = (W : ZMod V) * (classSum L f r : ZMod V) := fun r ↦ by
      rw [hf_cls r]; exact hFeq r
    have hcol : ∀ c : Fin n, (coverCount L n c - 1) * (V - 1) + W * f c ≤ a c := by
      intro c
      have ha := hbase.le c
      rw [hB_eq] at ha
      have h1 : (coverCount L n c - 1) * (V - 1) ≤ (L - 1) * (V - 1) :=
        Nat.mul_le_mul_right _ (by have := coverCount_le_L L n c; omega)
      have hfc : f c ≤ c_val := by
        dsimp only [f]
        split_ifs with hlt
        · exact hFle ⟨c.1, hlt⟩
        · exact Nat.zero_le _
      have h2 : W * f c ≤ c_val * W := by rw [mul_comm]; exact Nat.mul_le_mul_right W hfc
      omega
    obtain ⟨cov, hcov⟩ := exists_blockCover_of_wAssign (by omega) hV hn hmatch hcol
    refine ⟨cov, ?_⟩
    rw [hcov, ← sum_classSum_eq (L := L) (by omega) f]
    have hsum : ∑ r : Fin L, classSum L f r = ∑ r : Fin L, F r :=
      Finset.sum_congr rfl fun r _ ↦ hf_cls r
    rw [hsum, hopt]
  -- Split on whether L ∣ p
  by_cases hdvd : L ∣ p
  · rcases hdvd with ⟨q, hq⟩
    have hp1 : 1 ≤ p := wPeriod_pos hV hW
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq; omega
      · exact hpos
    -- Since L ∣ p and L ≥ 2, p ≥ 2, so W ≠ V, hence W ≤ V - 1
    have hWlt : W ≤ V - 1 := by
      have hne : W ≠ V := by
        intro hEq
        subst hEq
        have hp_one : p = 1 := by
          rw [hp_def, wPeriod_eq_div_gcd hW, Nat.gcd_self, Nat.div_self (by omega)]
        have : L * q ≥ 2 * 1 := Nat.mul_le_mul hL hq1
        omega
      omega
    have hpdiv : p / L = q := by rw [hq, Nat.mul_div_right q (by omega)]
    have hc_succ : c_val + 1 = (L - 1) * q := by
      dsimp only [c_val]
      rw [hpdiv]
      have hLq : L * q = q + (L - 1) * q := by
        have : L = 1 + (L - 1) := by omega
        conv_lhs => rw [this]
        ring
      have hge1 : 1 ≤ (L - 1) * q := Nat.mul_le_mul (by omega : 1 ≤ L - 1) hq1
      omega
    -- Step 1: Obtain optimal (τ, F)
    obtain ⟨τ, F, hFlt, hFeq, _, hopt⟩ := exists_optimal_target hV hW hfin
    by_cases hall : ∀ r : Fin L, F r ≤ c_val
    · exact lift_all_le τ F hFeq hopt hall
    · -- There is a unique r₀ with F r₀ = c_val + 1 = (L - 1) * q
      push Not at hall
      rcases hall with ⟨r₀, hr₀_gt⟩
      have hr₀_eq : F r₀ = (L - 1) * q := by
        have hb := optimal_classWCost_bound hL hV hW hFlt hFeq hopt r₀
        rw [← hp_def, hq] at hb
        have hle : F r₀ ≤ (L - 1) * q := by
          have : L * F r₀ ≤ L * ((L - 1) * q) := by
            calc L * F r₀ ≤ (L - 1) * (L * q) := hb
              _ = L * ((L - 1) * q) := by ring
          exact Nat.le_of_mul_le_mul_left this (by omega)
        omega
      -- Subcase A: n ≤ 2 * L - 2
      by_cases hn_small : n ≤ 2 * L - 2
      · let f : Fin n → ℕ := fun c ↦ if h : c.1 < L then F ⟨c.1, h⟩ else 0
        have hf_cls : ∀ r : Fin L, classSum L f r = F r := classSum_placeFirst hn F
        have hmatch : ∀ r : Fin L,
            (classSum L a r : ZMod V) - τ = (W : ZMod V) * (classSum L f r : ZMod V) := fun r ↦ by
          rw [hf_cls r]; exact hFeq r
        have hcol : ∀ c : Fin n, (coverCount L n c - 1) * (V - 1) + W * f c ≤ a c := by
          intro c
          have ha := hbase.le c
          rw [hB_eq] at ha
          have hc_le : coverCount L n c ≤ L - 1 :=
            (coverCount_le_starts L n c).trans (by omega)
          have h1 : (coverCount L n c - 1) * (V - 1) ≤ (L - 2) * (V - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hfc : f c ≤ c_val + 1 := by
            dsimp only [f]
            split_ifs with hlt
            · have hb := optimal_classWCost_bound hL hV hW hFlt hFeq hopt ⟨c.1, hlt⟩
              rw [← hp_def, hq] at hb
              have : L * F ⟨c.1, hlt⟩ ≤ L * ((L - 1) * q) := by
                calc L * F ⟨c.1, hlt⟩ ≤ (L - 1) * (L * q) := hb
                  _ = L * ((L - 1) * q) := by ring
              have := Nat.le_of_mul_le_mul_left this (by omega)
              omega
            · exact Nat.zero_le _
          have h2 : W * f c ≤ c_val * W + W := by
            calc W * f c ≤ W * (c_val + 1) := Nat.mul_le_mul_left W hfc
              _ = c_val * W + W := by ring
          have h3 : (L - 2) * (V - 1) + (V - 1) = (L - 1) * (V - 1) := by
            have : L - 1 = (L - 2) + 1 := by omega
            conv_rhs => rw [this]
            ring
          omega
        obtain ⟨cov, hcov⟩ := exists_blockCover_of_wAssign (by omega) hV hn hmatch hcol
        refine ⟨cov, ?_⟩
        rw [hcov, ← sum_classSum_eq (L := L) (by omega) f]
        have hsum : ∑ r : Fin L, classSum L f r = ∑ r : Fin L, F r :=
          Finset.sum_congr rfl fun r _ ↦ hf_cls r
        rw [hsum, hopt]
      · -- Subcase B: n ≥ 2 * L - 1
        have hn_big : 2 * L - 1 ≤ n := by omega
        -- Ensure maximal class r₁ satisfies r₁ + L < n (shifting once if n = 2*L - 1, r₀ = L - 1)
        have hready :
            (∃ (τ' : ZMod V) (F' : Fin L → ℕ),
              (∀ r : Fin L, (classSum L a r : ZMod V) - τ' = (W : ZMod V) * (F' r : ZMod V)) ∧
              ((∑ r : Fin L, F' r : ℕ) : ENat) = classResidueBound L V W a ∧
              (∀ r : Fin L, F' r ≤ c_val)) ∨
            (∃ (τ' : ZMod V) (F' : Fin L → ℕ) (r₁ : Fin L),
              (∀ r : Fin L, F' r < p) ∧
              (∀ r : Fin L, (classSum L a r : ZMod V) - τ' = (W : ZMod V) * (F' r : ZMod V)) ∧
              ((∑ r : Fin L, F' r : ℕ) : ENat) = classResidueBound L V W a ∧
              F' r₁ = c_val + 1 ∧
              (∀ r : Fin L, r ≠ r₁ → F' r ≤ c_val) ∧
              r₁.1 + L < n) := by
          by_cases hr₀L : r₀.1 + L < n
          · right
            refine ⟨τ, F, r₀, hFlt, hFeq, hopt, by omega, fun r hne ↦ ?_, hr₀L⟩
            have hb := optimal_classWCost_bound hL hV hW hFlt hFeq hopt r
            rw [← hp_def, hq] at hb
            have hle : F r ≤ (L - 1) * q := by
              have : L * F r ≤ L * ((L - 1) * q) := by
                calc L * F r ≤ (L - 1) * (L * q) := hb
                  _ = L * ((L - 1) * q) := by ring
              exact Nat.le_of_mul_le_mul_left this (by omega)
            have hne_max : F r ≠ (L - 1) * q := fun hEq ↦
              hne (optimal_classWCost_unique_max hL hV hW hq hFlt hFeq hopt hEq hr₀_eq)
            omega
          · -- Must have n = 2 * L - 1 and r₀.1 = L - 1; shift τ to make F' r₀ = 0
            obtain ⟨τ', F', hF'lt, hF'eq, hopt', hF'zero⟩ :=
              optimal_classWCost_shift_zero hL hV hW hq hFlt hFeq hopt hr₀_eq
            by_cases hall' : ∀ r : Fin L, F' r ≤ c_val
            · exact Or.inl ⟨τ', F', hF'eq, hopt', hall'⟩
            · push Not at hall'
              rcases hall' with ⟨r₁, hr₁_gt⟩
              have hr₁_eq : F' r₁ = (L - 1) * q := by
                have hb := optimal_classWCost_bound hL hV hW hF'lt hF'eq hopt' r₁
                rw [← hp_def, hq] at hb
                have : L * F' r₁ ≤ L * ((L - 1) * q) := by
                  calc L * F' r₁ ≤ (L - 1) * (L * q) := hb
                    _ = L * ((L - 1) * q) := by ring
                have := Nat.le_of_mul_le_mul_left this (by omega)
                omega
              have hr₁_ne : r₁ ≠ r₀ := by
                intro hEq
                subst hEq
                omega
              have hr₁L : r₁.1 + L < n := by
                have hr₀_val : r₀.1 = L - 1 := by omega
                have hr₁_ne_val : r₁.1 ≠ r₀.1 := fun h ↦ hr₁_ne (Fin.ext h)
                omega
              right
              refine ⟨τ', F', r₁, hF'lt, hF'eq, hopt', by omega, fun r hne ↦ ?_, hr₁L⟩
              have hb := optimal_classWCost_bound hL hV hW hF'lt hF'eq hopt' r
              rw [← hp_def, hq] at hb
              have hle : F' r ≤ (L - 1) * q := by
                have : L * F' r ≤ L * ((L - 1) * q) := by
                  calc L * F' r ≤ (L - 1) * (L * q) := hb
                    _ = L * ((L - 1) * q) := by ring
                exact Nat.le_of_mul_le_mul_left this (by omega)
              have hne_max : F' r ≠ (L - 1) * q := fun hEq ↦
                hne (optimal_classWCost_unique_max hL hV hW hq hF'lt hF'eq hopt' hEq hr₁_eq)
              omega
        rcases hready with ⟨τ', F', hF'eq, hopt', hall'⟩ |
            ⟨τ', F', r₁, hF'lt, hF'eq, hopt', hr₁_eq, hother_le, hr₁L⟩
        · exact lift_all_le τ' F' hF'eq hopt' hall'
        · -- Subcase B1: c_val ≥ 1 -> split c_val + 1 as c_val at r₁ and 1 at r₁ + L
          by_cases hc1 : 1 ≤ c_val
          · let f : Fin n → ℕ := fun c ↦
              if h : c.1 < L then
                if c.1 = r₁.1 then c_val else F' ⟨c.1, h⟩
              else if c.1 = r₁.1 + L then 1 else 0
            have hf_cls : ∀ r : Fin L, classSum L f r = F' r :=
              classSum_splitTwo (by omega) F' r₁ hr₁L c_val 1 hr₁_eq.symm
            have hmatch : ∀ r : Fin L,
                (classSum L a r : ZMod V) - τ' = (W : ZMod V) * (classSum L f r : ZMod V) :=
              fun r ↦ by rw [hf_cls r]; exact hF'eq r
            have hcol : ∀ c : Fin n, (coverCount L n c - 1) * (V - 1) + W * f c ≤ a c := by
              intro c
              have ha := hbase.le c
              rw [hB_eq] at ha
              have h1 : (coverCount L n c - 1) * (V - 1) ≤ (L - 1) * (V - 1) :=
                Nat.mul_le_mul_right _ (by have := coverCount_le_L L n c; omega)
              have hfc : f c ≤ c_val := by
                dsimp only [f]
                split_ifs with hlt heq heq2
                · exact le_rfl
                · exact hother_le ⟨c.1, hlt⟩ (fun h ↦ heq (congrArg Fin.val h))
                · exact hc1
                · exact Nat.zero_le _
              have h2 : W * f c ≤ c_val * W := by
                rw [mul_comm]
                exact Nat.mul_le_mul_right W hfc
              omega
            obtain ⟨cov, hcov⟩ := exists_blockCover_of_wAssign (by omega) hV hn hmatch hcol
            refine ⟨cov, ?_⟩
            rw [hcov, ← sum_classSum_eq (L := L) (by omega) f]
            have hsum : ∑ r : Fin L, classSum L f r = ∑ r : Fin L, F' r :=
              Finset.sum_congr rfl fun r _ ↦ hf_cls r
            rw [hsum, hopt']
          · -- Subcase B2: c_val = 0 -> L = 2, q = 1, p = 2, B = V - 1; place 1 at column 0
            have hc0 : c_val = 0 := by omega
            have hL2 : L = 2 := by
              have : (L - 1) * q = 1 := by omega
              have h1 := Nat.eq_one_of_mul_eq_one_right this
              omega
            have hq_eq1 : q = 1 := by
              have : (L - 1) * q = 1 := by omega
              exact Nat.eq_one_of_mul_eq_one_left this
            -- Obtain an optimal (τ'', F'') with F'' 0 = 1 and all other classes = 0
            have hzero_case :
                ∃ (τ'' : ZMod V) (F'' : Fin L → ℕ),
                  (∀ r : Fin L,
                    (classSum L a r : ZMod V) - τ'' = (W : ZMod V) * (F'' r : ZMod V)) ∧
                  ((∑ r : Fin L, F'' r : ℕ) : ENat) = classResidueBound L V W a ∧
                  F'' ⟨0, by omega⟩ = 1 ∧
                  (∀ r : Fin L, r.1 ≠ 0 → F'' r = 0) := by
              by_cases hr₁0 : r₁.1 = 0
              · refine ⟨τ', F', hF'eq, hopt', ?_, fun r hr0 ↦ ?_⟩
                · have : r₁ = ⟨0, by omega⟩ := Fin.ext hr₁0
                  rw [← this, hr₁_eq, hc0]
                · have hne : r ≠ r₁ := fun h ↦ hr0 (by rw [h, hr₁0])
                  have := hother_le r hne
                  omega
              · -- Shift τ' by W * F' r₁ to move the unique 1 to class 0
                obtain ⟨τ'', F'', hF''lt, hF''eq, hopt'', hF''zero⟩ :=
                  optimal_classWCost_shift_zero hL hV hW hq hF'lt hF'eq hopt'
                    (by omega : F' r₁ = (L - 1) * q)
                have hsum_eq : ∑ r : Fin L, F'' r = 1 := by
                  have hF'sum : ∑ r : Fin L, F' r = 1 := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁), hr₁_eq, hc0]
                    have hz : ∑ r ∈ Finset.univ.erase r₁, F' r = 0 := by
                      refine Finset.sum_eq_zero fun r hr ↦ ?_
                      have := hother_le r (Finset.ne_of_mem_erase hr)
                      omega
                    omega
                  have heqE :
                      ((∑ r : Fin L, F'' r : ℕ) : ENat) = ((∑ r : Fin L, F' r : ℕ) : ENat) :=
                    hopt''.trans hopt'.symm
                  rw [Nat.cast_inj.1 heqE, hF'sum]
                have h0_eq : F'' ⟨0, by omega⟩ = 1 := by
                  have hne0 : (⟨0, by omega⟩ : Fin L) ≠ r₁ :=
                    fun h ↦ hr₁0 (congrArg Fin.val h).symm
                  have hother0 : ∀ r : Fin L, r ≠ ⟨0, by omega⟩ → F'' r = 0 := by
                    intro r hr
                    have hreq : r = r₁ := by
                      ext
                      have h1 := r.2
                      have h2 := r₁.2
                      have h3 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
                      omega
                    rw [hreq, hF''zero]
                  rw [← Finset.add_sum_erase _ _
                    (Finset.mem_univ (⟨0, by omega⟩ : Fin L))] at hsum_eq
                  have hz : ∑ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin L), F'' r = 0 :=
                    Finset.sum_eq_zero fun r hr ↦ hother0 r (Finset.ne_of_mem_erase hr)
                  omega
                refine ⟨τ'', F'', hF''eq, hopt'', h0_eq, fun r hr0 ↦ ?_⟩
                have hreq : r = r₁ := by
                  ext
                  have h1 := r.2
                  have h2 := r₁.2
                  omega
                rw [hreq, hF''zero]
            obtain ⟨τ'', F'', hF''eq, hopt'', hF''0, hF''rest⟩ := hzero_case
            let f : Fin n → ℕ := fun c ↦ if h : c.1 < L then F'' ⟨c.1, h⟩ else 0
            have hf_cls : ∀ r : Fin L, classSum L f r = F'' r :=
              classSum_placeFirst hn F''
            have hmatch : ∀ r : Fin L,
                (classSum L a r : ZMod V) - τ'' = (W : ZMod V) * (classSum L f r : ZMod V) :=
              fun r ↦ by rw [hf_cls r]; exact hF''eq r
            have hcol : ∀ c : Fin n, (coverCount L n c - 1) * (V - 1) + W * f c ≤ a c := by
              intro c
              have ha := hbase.le c
              rw [hB_eq, hc0, hL2] at ha
              by_cases hc_zero : c.1 = 0
              · have hm1 : coverCount L n c ≤ 1 := by
                  have := coverCount_le_succ L n c
                  omega
                have hfc : f c = 1 := by
                  dsimp only [f]
                  have hlt : c.1 < L := by omega
                  simp only [hlt, ↓reduceDIte]
                  have : (⟨c.1, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext hc_zero
                  rw [this, hF''0]
                rw [hfc]
                have : coverCount L n c - 1 = 0 := by omega
                rw [this]
                omega
              · have hfc : f c = 0 := by
                  dsimp only [f]
                  split_ifs with hlt
                  · exact hF''rest ⟨c.1, hlt⟩ hc_zero
                  · rfl
                rw [hfc]
                have h1 : (coverCount L n c - 1) * (V - 1) ≤ (2 - 1) * (V - 1) := by
                  have hle := coverCount_le_L L n c
                  exact Nat.mul_le_mul_right _ (by omega)
                omega
            obtain ⟨cov, hcov⟩ := exists_blockCover_of_wAssign (by omega) hV hn hmatch hcol
            refine ⟨cov, ?_⟩
            rw [hcov, ← sum_classSum_eq (L := L) (by omega) f]
            have hsum : ∑ r : Fin L, classSum L f r = ∑ r : Fin L, F'' r :=
              Finset.sum_congr rfl fun r _ ↦ hf_cls r
            rw [hsum, hopt'']
  · -- L ∤ p: every optimal F r ≤ c_val automatically
    obtain ⟨τ, F, hFlt, hFeq, _, hopt⟩ := exists_optimal_target hV hW hfin
    refine lift_all_le τ F hFeq hopt fun r ↦ ?_
    have hb := optimal_classWCost_bound hL hV hW hFlt hFeq hopt r
    have hrem_pos : 0 < p % L := Nat.pos_of_ne_zero (fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : p % L < L := Nat.mod_lt p (by omega)
    have hdm := Nat.div_add_mod p L
    have hp1 : 1 ≤ p := wPeriod_pos hV hW
    have hqle : p / L ≤ p - 1 := by
      have : p / L ≤ p / 2 := Nat.div_le_div_left hL (by omega)
      omega
    have hdecomp : (L - 1) * p = (L - p % L) + L * c_val := by
      dsimp only [c_val]
      zify [hL, hp1, hqle, (by omega : p % L ≤ L), (by omega : 1 ≤ L)]
      have hdmZ : (L : ℤ) * (p / L : ℕ) + (p % L : ℕ) = (p : ℕ) := by exact_mod_cast hdm
      linarith
    have hlt : L * F r < L * (c_val + 1) := by
      rw [hdecomp] at hb
      have : L * (c_val + 1) = L + L * c_val := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega

/-- **Theorem 1 (`thm:exact`, repaired exactness under a heavy base for `W ≤ V` and `L ≤ n`)**:
for any `L ≥ 2`, `1 ≤ W ≤ V`, and `n ≥ L`, if `min_c a_c ≥ B(L, V, W)`, then Algorithm 1 is
exact: `K̂ = K⋆`. -/
theorem exactness_of_W_le_V {L V W n : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hWV : W ≤ V) (hn : L ≤ n) {a : Fin n → ℕ}
    (hbase : HasHeavyBase (heavyBaseThreshold L V W) a) :
    residueBound L V W hn a = optCost L V W a := by
  apply le_antisymm (residueBound_le_optCost (by omega) hV hn a)
  rw [residueBound_eq_classResidueBound (by omega) hV hn a]
  by_cases htop : classResidueBound L V W a = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨cov, hcov⟩ := exists_blockCover_of_heavyBase hL hV hW hWV hn hbase htop
    rw [← hcov]
    exact optCost_le_wCost cov

/-! ### Counterexamples Showing Necessity of `W ≤ V` (or `L ∤ p` / `B'`) and `L ≤ n` -/

/-- Counterexample showing that Theorem 1 fails without `W ≤ V` (or `L ∤ lcm(V, W) / W` / `B'`):
for `(L, V, W) = (2, 2, 3)` and `a = ![2, 1]` (`n = 2 = L`), we have `B(2, 2, 3) = 1`,
`HasHeavyBase 1 ![2, 1]`, Algorithm 1 returns `K̂ = 1`, yet no feasible block cover exists
(`K⋆ = ⊤`). -/
theorem exactness_counterexample_W_gt_V :
    heavyBaseThreshold 2 2 3 = 1 ∧
    HasHeavyBase (heavyBaseThreshold 2 2 3) (![2, 1] : Fin 2 → ℕ) ∧
    residueBound 2 2 3 (le_refl 2) (![2, 1] : Fin 2 → ℕ) = 1 ∧
    optCost 2 2 3 (![2, 1] : Fin 2 → ℕ) = ⊤ ∧
    residueBound 2 2 3 (le_refl 2) (![2, 1] : Fin 2 → ℕ) ≠
      optCost 2 2 3 (![2, 1] : Fin 2 → ℕ) := by
  have hB : heavyBaseThreshold 2 2 3 = 1 := by
    rw [heavyBaseThreshold_eq (by omega) (by omega) (by omega), wPeriod_eq_lcm_div]
    decide
  have hbase : HasHeavyBase (heavyBaseThreshold 2 2 3) (![2, 1] : Fin 2 → ℕ) := by
    rw [hB]
    refine hasHeavyBase_of_forall fun c ↦ ?_
    fin_cases c <;> decide
  have hKhat : residueBound 2 2 3 (le_refl 2) (![2, 1] : Fin 2 → ℕ) = 1 := by
    rw [residueBound_eq_classResidueBound (by omega) (by omega) (le_refl 2)]
    have hS0 : classSum 2 (![2, 1] : Fin 2 → ℕ) 0 = 2 := by rw [classSum_eq_sum]; decide
    have hS1 : classSum 2 (![2, 1] : Fin 2 → ℕ) 1 = 1 := by rw [classSum_eq_sum]; decide
    apply le_antisymm
    · refine le_trans (classResidueBound_le_sum _ (0 : ZMod 2)) ?_
      rw [Fin.sum_univ_two]
      have h0 : minClassWCost 2 2 3 (![2, 1] : Fin 2 → ℕ) 0 0 ≤ 0 := by
        refine minClassWCost_le_of_eq ?_
        rw [hS0]; decide
      have h1 : minClassWCost 2 2 3 (![2, 1] : Fin 2 → ℕ) 1 0 ≤ 1 := by
        refine minClassWCost_le_of_eq ?_
        rw [hS1]; decide
      exact le_trans (add_le_add h0 h1) (by decide)
    · rw [le_classResidueBound_iff]
      intro τ
      rw [Fin.sum_univ_two]
      fin_cases τ
      · have h1 : (1 : ENat) ≤ minClassWCost 2 2 3 (![2, 1] : Fin 2 → ℕ) 1 0 := by
          rw [le_minClassWCost_iff]
          intro f hf
          rw [hS1] at hf
          rcases Nat.eq_zero_or_pos f with rfl | hpos
          · exfalso; revert hf; decide
          · exact Nat.cast_le.2 hpos
        exact le_trans h1 le_add_self
      · have h0 : (1 : ENat) ≤ minClassWCost 2 2 3 (![2, 1] : Fin 2 → ℕ) 0 1 := by
          rw [le_minClassWCost_iff]
          intro f hf
          rw [hS0] at hf
          rcases Nat.eq_zero_or_pos f with rfl | hpos
          · exfalso; revert hf; decide
          · exact Nat.cast_le.2 hpos
        exact le_trans h0 le_self_add
  have hKstar : optCost 2 2 3 (![2, 1] : Fin 2 → ℕ) = ⊤ := by
    rw [optCost_eq_top_iff]
    refine ⟨fun cov ↦ ?_⟩
    have hc0 := cov.cover 0
    have hc1 := cov.cover 1
    have hH0 : horizCover 2 cov.t 0 = cov.t 0 := by
      rw [horizCover_eq_sum]
      have hfilt : Finset.univ.filter
          (fun j : Fin 2 ↦
            j.1 + 2 ≤ 2 ∧ j.1 ≤ (0 : Fin 2).1 ∧ (0 : Fin 2).1 < j.1 + 2) = {0} := by
        decide
      rw [hfilt, Finset.sum_singleton]
    have hH1 : horizCover 2 cov.t 1 = cov.t 0 := by
      rw [horizCover_eq_sum]
      have hfilt : Finset.univ.filter
          (fun j : Fin 2 ↦
            j.1 + 2 ≤ 2 ∧ j.1 ≤ (1 : Fin 2).1 ∧ (1 : Fin 2).1 < j.1 + 2) = {0} := by
        decide
      rw [hfilt, Finset.sum_singleton]
    rw [hH0] at hc0
    rw [hH1] at hc1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    omega
  refine ⟨hB, hbase, hKhat, hKstar, ?_⟩
  rw [hKhat, hKstar]
  exact ENat.natCast_ne_top 1

/-- Counterexample showing that `L ≤ n` is also necessary even when `W < V`: for `(3, 5, 3)`
(Table 1, `B = 17`) and `a = ![17]` (`n = 1 < 3`), `classResidueBound 3 5 3 ![17] = 2` while
`optCost 3 5 3 ![17] = 4`. -/
theorem exactness_counterexample_n_lt_L :
    heavyBaseThreshold 3 5 3 = 17 ∧
    HasHeavyBase (heavyBaseThreshold 3 5 3) (![17] : Fin 1 → ℕ) ∧
    classResidueBound 3 5 3 (![17] : Fin 1 → ℕ) = 2 ∧
    optCost 3 5 3 (![17] : Fin 1 → ℕ) = 4 ∧
    classResidueBound 3 5 3 (![17] : Fin 1 → ℕ) < optCost 3 5 3 (![17] : Fin 1 → ℕ) := by
  have hB : heavyBaseThreshold 3 5 3 = 17 := by
    rw [heavyBaseThreshold_eq (by omega) (by omega) (by omega), wPeriod_eq_lcm_div]
    decide
  have hbase : HasHeavyBase (heavyBaseThreshold 3 5 3) (![17] : Fin 1 → ℕ) := by
    rw [hB]
    refine hasHeavyBase_of_forall fun c ↦ ?_
    fin_cases c
    decide
  have hS0 : classSum 3 (![17] : Fin 1 → ℕ) 0 = 17 := by rw [classSum_eq_sum]; decide
  have hS1 : classSum 3 (![17] : Fin 1 → ℕ) 1 = 0 := by rw [classSum_eq_sum]; decide
  have hS2 : classSum 3 (![17] : Fin 1 → ℕ) 2 = 0 := by rw [classSum_eq_sum]; decide
  have hKhat : classResidueBound 3 5 3 (![17] : Fin 1 → ℕ) = 2 := by
    apply le_antisymm
    · refine le_trans (classResidueBound_le_sum _ (2 : ZMod 5)) ?_
      rw [Fin.sum_univ_three]
      have h0 : minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) 0 2 ≤ 0 := by
        refine minClassWCost_le_of_eq ?_; rw [hS0]; decide
      have h1 : minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) 1 2 ≤ 1 := by
        refine minClassWCost_le_of_eq ?_; rw [hS1]; decide
      have h2 : minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) 2 2 ≤ 1 := by
        refine minClassWCost_le_of_eq ?_; rw [hS2]; decide
      calc minClassWCost 3 5 3 ![17] 0 2 + minClassWCost 3 5 3 ![17] 1 2 +
            minClassWCost 3 5 3 ![17] 2 2
          ≤ (0 : ENat) + 1 + 1 := add_le_add (add_le_add h0 h1) h2
        _ = 2 := by decide
    · rw [le_classResidueBound_iff]
      intro τ
      rw [Fin.sum_univ_three]
      have lb_cls : ∀ (r : Fin 3) (k : ℕ),
          (∀ f : ℕ, f < k →
            (classSum 3 (![17] : Fin 1 → ℕ) r : ZMod 5) - τ ≠ 3 * (f : ZMod 5)) →
          (k : ENat) ≤ minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) r τ := by
        intro r k hk
        rw [le_minClassWCost_iff]
        intro f hf
        refine Nat.cast_le.2 ?_
        by_contra hlt
        exact hk f (by omega) hf
      fin_cases τ
      · have h0 : (4 : ENat) ≤ minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) 0 0 := by
          refine lb_cls 0 4 fun f hf ↦ ?_
          rw [hS0]; interval_cases f <;> decide
        calc (2 : ENat) ≤ 4 := by decide
          _ ≤ minClassWCost 3 5 3 ![17] 0 0 := h0
          _ ≤ _ := le_trans le_self_add le_self_add
      · have h0 : (2 : ENat) ≤ minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) 0 1 := by
          refine lb_cls 0 2 fun f hf ↦ ?_
          rw [hS0]; interval_cases f <;> decide
        exact le_trans h0 (le_trans le_self_add le_self_add)
      · have h1 : (1 : ENat) ≤ minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) 1 2 := by
          refine lb_cls 1 1 fun f hf ↦ ?_
          rw [hS1]; interval_cases f; decide
        have h2 : (1 : ENat) ≤ minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) 2 2 := by
          refine lb_cls 2 1 fun f hf ↦ ?_
          rw [hS2]; interval_cases f; decide
        calc (2 : ENat) = 0 + 1 + 1 := by decide
          _ ≤ minClassWCost 3 5 3 ![17] 0 2 + minClassWCost 3 5 3 ![17] 1 2 +
              minClassWCost 3 5 3 ![17] 2 2 :=
            add_le_add (add_le_add bot_le h1) h2
      · have h0 : (3 : ENat) ≤ minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) 0 3 := by
          refine lb_cls 0 3 fun f hf ↦ ?_
          rw [hS0]; interval_cases f <;> decide
        calc (2 : ENat) ≤ 3 := by decide
          _ ≤ minClassWCost 3 5 3 ![17] 0 3 := h0
          _ ≤ _ := le_trans le_self_add le_self_add
      · have h1 : (2 : ENat) ≤ minClassWCost 3 5 3 (![17] : Fin 1 → ℕ) 1 4 := by
          refine lb_cls 1 2 fun f hf ↦ ?_
          rw [hS1]; interval_cases f <;> decide
        calc (2 : ENat) ≤ minClassWCost 3 5 3 ![17] 1 4 := h1
          _ ≤ minClassWCost 3 5 3 ![17] 0 4 + minClassWCost 3 5 3 ![17] 1 4 := le_add_self
          _ ≤ _ := le_self_add
  have hKstar : optCost 3 5 3 (![17] : Fin 1 → ℕ) = 4 := by
    apply le_antisymm
    · let cov : BlockCover 3 5 3 (![17] : Fin 1 → ℕ) :=
        { t := fun _ ↦ 0
          s := fun _ ↦ 1
          f := fun _ ↦ 4
          t_support := fun _ _ ↦ rfl
          cover := fun c ↦ by
            fin_cases c
            rw [horizCover_eq_sum]
            decide }
      have hcost : cov.wCost = 4 := by
        rw [BlockCover.wCost_eq_sum]
        decide
      exact (optCost_le_wCost cov).trans (by rw [hcost]; simp)
    · rw [le_optCost_iff]
      intro cov
      have hc0 := cov.cover 0
      have hH0 : horizCover 3 cov.t 0 = 0 := by
        rw [horizCover_eq_sum]
        have hfilt : Finset.univ.filter
            (fun j : Fin 1 ↦
              j.1 + 3 ≤ 1 ∧ j.1 ≤ (0 : Fin 1).1 ∧ (0 : Fin 1).1 < j.1 + 3) = ∅ := by
          decide
        rw [hfilt, Finset.sum_empty]
      rw [hH0] at hc0
      simp only [Matrix.cons_val_zero, zero_add] at hc0
      have hcost : cov.wCost = cov.f 0 := by
        rw [BlockCover.wCost_eq_sum]
        exact Fin.sum_univ_one cov.f
      rw [hcost]
      change ((4 : ℕ) : ENat) ≤ (cov.f 0 : ENat)
      exact Nat.cast_le.2 (by omega)
  refine ⟨hB, hbase, hKhat, hKstar, ?_⟩
  rw [hKhat, hKstar]
  decide

end Papers.arxiv_2607_23460
