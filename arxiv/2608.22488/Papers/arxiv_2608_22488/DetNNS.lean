module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22488.Defs
public import Papers.arxiv_2608_22488.L1FixedScaleNNS
public import Papers.arxiv_2608_22488.L2ToL1Embed

import Papers.arxiv_2608_22488.CentroidSplit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Approximate Nearest-Neighbor Search in $\ell_1^d$ and $\ell_2^d$ (Theorem 3.2)

Unconditional formalization of Theorem 3.2 (`thm:deterministic-nns`, `main.tex:1235-1248`) under
standard Lean axioms:
1. A deterministic threshold-component balanced cluster decomposition
   (`exists_balanced_cluster_split`) partitions any finite dataset $S \subseteq \ell_1^m$
   ($|S| \ge 16$) into a balanced cluster $U \subseteq S$ ($\frac{1}{3}|S| \le |U| \le
   \frac{2}{3}|S|$)
   of diameter $\le |S| \cdot R^*$ separated from $S \setminus U$ by distance $\ge R^*$.
2. A deterministic centroid tree (`CentroidTree`, `buildCentroidTree`) reduces arbitrary aspect
   ratio $O(c)$-ANN in $\ell_1^m$ to $O(\log n)$ fixed-scale $(c, R_t)$-ANN instances
   (`L1FixedScaleNNS`) per node, losing only a factor $(1 + \frac{1}{2n})^n < 2$ across all levels.
3. Composing with the explicit deterministic $\sqrt{3}$-distortion embedding
   $\ell_2^d \hookrightarrow \ell_1^{O(d^4)}$ (`L2ToL1Embed`) yields Theorem 3.2 for both
   $\ell_1^d$ (`thm_deterministic_nns_l1`) and $\ell_2^d$ (`thm_deterministic_nns_l2`).

## Main definitions

- `l1DetANN`: deterministic $O(\epsilon^{-2}\log\log n)$-ANN data structure in $\ell_1^d$.
- `l2DetANN`: deterministic $O(\epsilon^{-2}\log\log n)$-ANN data structure in $\ell_2^d$.

## Main results

- `thm_deterministic_nns_l1`: Theorem 3.2 (`thm:deterministic-nns`, `main.tex:1235-1248`) for
  $\ell_1^d$.
- `thm_deterministic_nns_l2`: Theorem 3.2 (`thm:deterministic-nns`, `main.tex:1235-1248`) for
  $\ell_2^d$.
-/

public section

namespace Papers.arxiv_2608_22488

open scoped BigOperators

/-! ### Deterministic centroid tree in $\ell_1^m$ -/

/-- Number of dyadic fixed-scale layers per centroid-tree node:
`T = ⌈log_2(32 * K * n^2)⌉ + 2`. -/
noncomputable def centroidNumScales (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 (32 * detNNSFactor n ε * n ^ 2) + 2

private theorem centroidNumScales_le {n : ℕ} (hn : 16 ≤ n) {ε : ℝ} (hε0 : 0 < ε) :
    (centroidNumScales n ε : ℝ) ≤ 12 * Real.logb 2 n := by
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hn
  have hlogN_le_n : Real.logb 2 n ≤ (n : ℝ) := by
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : Real.log (n / 2) ≤ (n : ℝ) / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hn_pos.ne' (by norm_num)] at h1
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [Real.log_two_lt_d9]
  set M : ℕ := 32 * detNNSFactor n ε * n ^ 2
  have hM_le : (M : ℝ) ≤ 2 ^ (26 : ℕ) * (n : ℝ) ^ 4 := by
    have hK := detNNSFactor_le_logSq hn hε0
    have hlog2_le : (Real.logb 2 n) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlogN_le_n 2
    have hK_n2 : (detNNSFactor n ε : ℝ) ≤ 1600000 * (n : ℝ) ^ 2 := by nlinarith
    have hcast : (M : ℝ) = 32 * (detNNSFactor n ε : ℝ) * (n : ℝ) ^ 2 := by
      unfold M; push_cast; ring
    rw [hcast]
    have hconst : (32 : ℝ) * 1600000 ≤ (2 : ℝ) ^ (26 : ℕ) := by norm_num
    nlinarith [sq_nonneg (n : ℝ)]
  have hclog_le : (Nat.clog 2 M : ℝ) ≤ Real.logb 2 M + 1 := by
    by_cases hM1 : M ≤ 1
    · have h0 : Nat.clog 2 M = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hM1 with hM0 | hM1'
        · rw [hM0]; simp
        · rw [hM1']; simp
      rw [h0, Nat.cast_zero]
      have : 0 ≤ Real.logb 2 M := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hM1 with hM0 | hM1'
        · rw [hM0]; simp
        · rw [hM1']; simp
      linarith
    · push Not at hM1
      have hclog_pos : 1 ≤ Nat.clog 2 M := Nat.clog_pos (by norm_num) hM1
      have hprev : 2 ^ (Nat.clog 2 M - 1) < M := by
        by_contra hle
        push Not at hle
        have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 hle
        omega
      have hprev_r : (2 : ℝ) ^ (Nat.clog 2 M - 1 : ℕ) < (M : ℝ) := by exact_mod_cast hprev
      have hlt : ((Nat.clog 2 M - 1 : ℕ) : ℝ) < Real.logb 2 M := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity),
          Real.rpow_natCast]
        exact hprev_r
      have hcast : ((Nat.clog 2 M - 1 : ℕ) : ℝ) = (Nat.clog 2 M : ℝ) - 1 := by
        rw [Nat.cast_sub hclog_pos, Nat.cast_one]
      linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hK32 := detNNSFactor_ge_32 n ε
    unfold M; positivity
  have hlogM_le : Real.logb 2 M ≤ 26 + 4 * Real.logb 2 n := by
    calc Real.logb 2 M
        ≤ Real.logb 2 ((2 : ℝ) ^ (26 : ℕ) * (n : ℝ) ^ 4) :=
          Real.logb_le_logb_of_le (by norm_num) hM_pos hM_le
      _ = Real.logb 2 ((2 : ℝ) ^ (26 : ℕ)) + Real.logb 2 ((n : ℝ) ^ 4) :=
          Real.logb_mul (by positivity) (by positivity)
      _ = 26 + 4 * Real.logb 2 n := by
          rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  unfold centroidNumScales
  push_cast
  linarith

/-- Deterministic centroid tree carrying the precomputed fixed-scale query functions and
resource counters at each internal node. -/
private inductive CTree (m : ℕ) where
  | leaf (pts : List (L1 m)) (hne : pts ≠ []) : CTree m
  | node (n : ℕ) (U : Finset (L1 m)) (Rstar : ℝ) (pU : L1 m) (T : ℕ) (hT : 0 < T)
      (queryFS : Fin T → L1 m → Timed (L1 m))
      (spaceFS prepFS : ℕ)
      (inChild outChild : CTree m) : CTree m

namespace CTree

/-- Total memory usage (machine words) of a `CTree`. -/
private def space {m : ℕ} : CTree m → ℕ
  | .leaf pts _ => pts.length * m + 1
  | .node _ _ _ _ _ _ _ sp _ inC outC => sp + inC.space + outC.space

/-- Total preprocessing time (real-RAM steps) of a `CTree`. -/
private def prepSteps {m : ℕ} : CTree m → ℕ
  | .leaf pts _ => pts.length * m + 1
  | .node _ _ _ _ _ _ _ _ pr inC outC => pr + inC.prepSteps + outC.prepSteps

/-- Timed query on a `CTree`: branches into `outChild` if `dist q pU > 4 n² R*`, into `inChild`
or `outChild` if the finest fixed-scale query hits within `R*/4`, and otherwise queries all `T`
fixed-scale layers and returns the best candidate without recursing. -/
private noncomputable def query {m : ℕ} : CTree m → L1 m → Timed (L1 m)
  | .leaf pts hne, q =>
    let cands := pts.map (fun p => Timed.tick (m + 1) p)
    have hc : cands ≠ [] := by simp [cands, hne]
    argminTimedL1 q cands hc
  | .node n U Rstar pU T hT qFS _ _ inC outC, q => by
    classical
    exact Timed.bind (Timed.tick (m + 1) (dist q pU)) (fun d0 =>
      if 4 * (n : ℝ) ^ 2 * Rstar < d0 then
        outC.query q
      else
        Timed.bind (qFS ⟨0, hT⟩ q) (fun y0 =>
          if dist q y0 ≤ Rstar / 4 then
            if y0 ∈ U then inC.query q else outC.query q
          else
            let cands := (List.finRange T).map (fun t => qFS t q)
            have hc : cands ≠ [] := List.length_pos_iff_ne_nil.1 (by simp [cands, hT])
            argminTimedL1 q cands hc))

end CTree

private noncomputable def pickMem {α : Type*} (S : Finset α) (h : S.Nonempty) : α :=
  Classical.choose (show ∃ x, x ∈ S from h)

private theorem pickMem_mem {α : Type*} (S : Finset α) (h : S.Nonempty) : pickMem S h ∈ S :=
  Classical.choose_spec (show ∃ x, x ∈ S from h)

/-- Recursively build the deterministic `CTree` on `S : Finset (L1 m)` (`2 ≤ S.card ≤ n`). -/
private noncomputable def buildCTree {m : ℕ} (n : ℕ) (S : Finset (L1 m)) (hSne : S.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) : CTree m :=
  if hS16 : 16 ≤ S.card then
    let hex := exists_balanced_cluster_split S hS16
    let Rstar : ℝ := hex.choose
    let U : Finset (L1 m) := hex.choose_spec.choose
    have hprop := hex.choose_spec.choose_spec
    have hU_sub : U ⊆ S := hprop.2.1
    have hU_lo : S.card ≤ 3 * U.card := hprop.2.2.1
    have hU_hi : 3 * U.card ≤ 2 * S.card := hprop.2.2.2.1
    have hU_ne : U.Nonempty := Finset.card_pos.1 (by omega)
    let pU : L1 m := pickMem U hU_ne
    have hpU_U : pU ∈ U := pickMem_mem U hU_ne
    let Sout : Finset (L1 m) := by
      classical
      exact insert pU (S \ U)
    have hSout_ne : Sout.Nonempty := by
      classical
      exact Finset.insert_nonempty pU (S \ U)
    have hU_lt : U.card < S.card := by omega
    have hSout_lt : Sout.card < S.card := by
      classical
      have hpU_not : pU ∉ S \ U := fun h => (Finset.mem_sdiff.1 h).2 hpU_U
      have hcard : Sout.card = (S \ U).card + 1 := Finset.card_insert_of_notMem hpU_not
      have hsdiff : (S \ U).card = S.card - U.card := Finset.card_sdiff_of_subset hU_sub
      have hle : U.card ≤ S.card := Finset.card_le_card hU_sub
      omega
    let T : ℕ := centroidNumScales n ε
    have hT : 0 < T := by unfold T centroidNumScales; omega
    let cFix : ℝ := 2 * (detNNSFactor n ε : ℝ)
    let R0 : ℝ := Rstar / (4 * cFix)
    let fsDS : Fin T → L1FixedScaleANN S := fun t =>
      l1FixedScaleANN n S hSne (R := (2 : ℝ) ^ t.val * R0) hε0
    let spFS : ℕ := (∑ t : Fin T, (fsDS t).space) + S.card * m + 1
    let prFS : ℕ := (∑ t : Fin T, (fsDS t).prepSteps) + S.card ^ 3 * m + 1
    let inC : CTree m := buildCTree n U hU_ne hε0
    let outC : CTree m := buildCTree n Sout hSout_ne hε0
    .node n U Rstar pU T hT (fun t q => (fsDS t).query q) spFS prFS inC outC
  else
    .leaf S.toList (by simp [hSne.ne_empty])
termination_by S.card
decreasing_by
  · exact hU_lt
  · exact hSout_lt

/-- Combined soundness, query-step, space, and preprocessing-time invariants of `buildCTree`. -/
private structure CTreeSpec {m : ℕ} (n : ℕ) (S : Finset (L1 m)) (ε : ℝ) (tree : CTree m)
  : Prop where
  query_mem : ∀ q : L1 m, (tree.query q).val ∈ S
  query_approx : ∀ q : L1 m, ∀ x ∈ S,
    dist q (tree.query q).val ≤
      (1 + 1 / (2 * (n : ℝ))) ^ S.card * (4 * (detNNSFactor n ε : ℝ)) * dist q x
  query_steps_le : ∀ q : L1 m,
    ((tree.query q).steps : ℝ) ≤
      (4 * Real.logb 2 (S.card : ℝ) + (centroidNumScales n ε : ℝ) + 2) *
        (4 * 10 ^ 7 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * Real.logb 2 n)
  space_le :
    (tree.space : ℝ) ≤
      10 * ((S.card : ℝ) - 1) * (Real.logb 2 (S.card : ℝ) + 1) * (centroidNumScales n ε : ℝ) *
        (5 * 10 ^ 7 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * ε⁻¹ * (n : ℝ) ^ ε * Real.logb 2 n)
  prep_le :
    (tree.prepSteps : ℝ) ≤
      (2 * (S.card : ℝ) - 3) * (centroidNumScales n ε : ℝ) *
        (5 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9)

/-- Inductive space and preprocessing step for `buildCTree_spec`, factored over opaque child and
fixed-scale counters to keep elaboration well within heartbeat limits. -/
private theorem buildCTree_step_space_prep {m n T sCard uCard outCard spIn spOut prIn prOut : ℕ}
    (hm : 1 ≤ m) (hn : 16 ≤ n) (hT2 : 2 ≤ T) (hs2 : 2 ≤ sCard) (hsN : sCard ≤ n)
    (hu2 : 2 ≤ uCard) (ho2 : 2 ≤ outCard) (hsum : uCard + outCard = sCard + 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlogU : Real.logb 2 (uCard : ℝ) ≤ Real.logb 2 (sCard : ℝ) - 1 / 4)
    (hlogOut : Real.logb 2 (outCard : ℝ) ≤ Real.logb 2 (sCard : ℝ) - 1 / 4)
    (spFS prFS : Fin T → ℕ)
    (hspFS : ∀ t : Fin T, (spFS t : ℝ) ≤
      4 * 10 ^ 7 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * ε⁻¹ * (sCard : ℝ) *
        (n : ℝ) ^ ε * Real.logb 2 n)
    (hprFS : ∀ t : Fin T, (prFS t : ℝ) ≤ 4 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9)
    (hspIn : (spIn : ℝ) ≤ 10 * ((uCard : ℝ) - 1) * (Real.logb 2 uCard + 1) * (T : ℝ) *
      (5 * 10 ^ 7 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * ε⁻¹ * (n : ℝ) ^ ε * Real.logb 2 n))
    (hspOut : (spOut : ℝ) ≤ 10 * ((outCard : ℝ) - 1) * (Real.logb 2 outCard + 1) * (T : ℝ) *
      (5 * 10 ^ 7 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * ε⁻¹ * (n : ℝ) ^ ε * Real.logb 2 n))
    (hprIn : (prIn : ℝ) ≤
      (2 * (uCard : ℝ) - 3) * (T : ℝ) * (5 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9))
    (hprOut : (prOut : ℝ) ≤
      (2 * (outCard : ℝ) - 3) * (T : ℝ) * (5 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9)) :
    ((((∑ t : Fin T, spFS t) + sCard * m + 1) + spIn + spOut : ℕ) : ℝ) ≤
      10 * ((sCard : ℝ) - 1) * (Real.logb 2 sCard + 1) * (T : ℝ) *
        (5 * 10 ^ 7 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * ε⁻¹ * (n : ℝ) ^ ε * Real.logb 2 n) ∧
    ((((∑ t : Fin T, prFS t) + sCard ^ 3 * m + 1) + prIn + prOut : ℕ) : ℝ) ≤
      (2 * (sCard : ℝ) - 3) * (T : ℝ) * (5 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9) := by
  set logN : ℝ := Real.logb 2 (n : ℝ)
  set logM : ℝ := Real.logb 2 (m : ℝ)
  set Sfs : ℝ := 5 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN
  set Pfs : ℝ := 5 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogM_nn : 0 ≤ logM := Real.logb_nonneg (by norm_num) hm1
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn16]
  have hlogN_ge4 : (4 : ℝ) ≤ logN := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hn
  have hs2_r : (2 : ℝ) ≤ (sCard : ℝ) := by exact_mod_cast hs2
  have hs_le_n : (sCard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsN
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hεinv_gt1 : 1 < ε⁻¹ := one_lt_inv_iff₀.2 ⟨hε0, hε1⟩
  have hneps_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by linarith only [hn16]) hε0.le
  have hSfs_pos : 0 < Sfs := by positivity
  have hsum_r : (uCard : ℝ) + (outCard : ℝ) = (sCard : ℝ) + 1 := by exact_mod_cast hsum
  refine ⟨?_, ?_⟩
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sum]
    have hsp_node : (∑ t : Fin T, (spFS t : ℝ)) + (sCard : ℝ) * (m : ℝ) + 1 ≤
        (sCard : ℝ) * (T : ℝ) * Sfs := by
      have hsum_fs : ∑ t : Fin T, (spFS t : ℝ) ≤
          (T : ℝ) * (4 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ * (sCard : ℝ) *
            (n : ℝ) ^ ε * logN) := by
        calc ∑ t : Fin T, (spFS t : ℝ)
            ≤ ∑ _t : Fin T, (4 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ * (sCard : ℝ) *
                (n : ℝ) ^ ε * logN) := Finset.sum_le_sum (fun t _ => hspFS t)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hSm : (sCard : ℝ) * (m : ℝ) + 1 ≤ (sCard : ℝ) * (T : ℝ) *
          (10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN) := by
        have hm7 : (m : ℝ) ≤ (m : ℝ) ^ 7 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 7 := pow_le_pow_right₀ hm1 (by omega)
        have h1a : (sCard : ℝ) * (m : ℝ) ≤ (sCard : ℝ) * (m : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_left hm7 (Nat.cast_nonneg _)
        have h1b : (1 : ℝ) ≤ (sCard : ℝ) * (m : ℝ) ^ 7 :=
          one_le_mul_of_one_le_of_one_le (by linarith only [hs2_r]) (one_le_pow₀ hm1)
        have h1 : (sCard : ℝ) * (m : ℝ) + 1 ≤ 2 * (sCard : ℝ) * (m : ℝ) ^ 7 := by
          linarith only [h1a, h1b]
        have ha : (1 : ℝ) ≤ (logM + 1) * ε⁻¹ :=
          one_le_mul_of_one_le_of_one_le (by linarith only [hlogM_nn]) (le_of_lt hεinv_gt1)
        have hb : (1 : ℝ) ≤ (n : ℝ) ^ ε * logN :=
          one_le_mul_of_one_le_of_one_le hneps_ge1 (by linarith only [hlogN_ge4])
        have hfac : (1 : ℝ) ≤ (T : ℝ) * ((logM + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN) := by
          have := one_le_mul_of_one_le_of_one_le (by linarith only [hT_ge2])
            (one_le_mul_of_one_le_of_one_le ha hb)
          linarith only [this]
        have h2 := mul_le_mul h1 hfac zero_le_one (by positivity)
        have hpos : 0 ≤ (sCard : ℝ) * (T : ℝ) * (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ *
            (n : ℝ) ^ ε * logN := by positivity
        linarith only [h2, hpos]
      have hpos : 0 ≤ (sCard : ℝ) * (T : ℝ) * (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ *
          (n : ℝ) ^ ε * logN := by positivity
      dsimp only [Sfs]
      linarith only [hsum_fs, hSm, hpos]
    have hU_sp : (spIn : ℝ) ≤
        10 * ((uCard : ℝ) - 1) * (Real.logb 2 sCard + 3 / 4) * (T : ℝ) * Sfs := by
      have h2 : Real.logb 2 uCard + 1 ≤ Real.logb 2 sCard + 3 / 4 := by linarith only [hlogU]
      have hnn : 0 ≤ 10 * ((uCard : ℝ) - 1) := by
        have hu2_r : (2 : ℝ) ≤ (uCard : ℝ) := by exact_mod_cast hu2
        linarith only [hu2_r]
      exact hspIn.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hnn) (Nat.cast_nonneg T))
        hSfs_pos.le)
    have hOut_sp : (spOut : ℝ) ≤
        10 * ((outCard : ℝ) - 1) * (Real.logb 2 sCard + 3 / 4) * (T : ℝ) * Sfs := by
      have h2 : Real.logb 2 outCard + 1 ≤ Real.logb 2 sCard + 3 / 4 := by linarith only [hlogOut]
      have hnn : 0 ≤ 10 * ((outCard : ℝ) - 1) := by
        have ho2_r : (2 : ℝ) ≤ (outCard : ℝ) := by exact_mod_cast ho2
        linarith only [ho2_r]
      exact hspOut.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hnn) (Nat.cast_nonneg T))
        hSfs_pos.le)
    have hsum_card : ((uCard : ℝ) - 1) + ((outCard : ℝ) - 1) = (sCard : ℝ) - 1 := by
      linarith only [hsum_r]
    have hcomb : (spIn : ℝ) + (spOut : ℝ) ≤
        10 * ((sCard : ℝ) - 1) * (Real.logb 2 sCard + 3 / 4) * (T : ℝ) * Sfs := by
      have hadd := add_le_add hU_sp hOut_sp
      have hrew : 10 * ((uCard : ℝ) - 1) * (Real.logb 2 sCard + 3 / 4) * (T : ℝ) * Sfs +
          10 * ((outCard : ℝ) - 1) * (Real.logb 2 sCard + 3 / 4) * (T : ℝ) * Sfs =
          10 * (((uCard : ℝ) - 1) + ((outCard : ℝ) - 1)) *
            (Real.logb 2 sCard + 3 / 4) * (T : ℝ) * Sfs := by ring
      rw [hrew, hsum_card] at hadd
      exact hadd
    have hslack : (sCard : ℝ) ≤ (5 / 2 : ℝ) * ((sCard : ℝ) - 1) := by linarith only [hs2_r]
    have hslack_mul := mul_le_mul_of_nonneg_right hslack
      (mul_nonneg (Nat.cast_nonneg T) hSfs_pos.le)
    have hident : 10 * ((sCard : ℝ) - 1) * (Real.logb 2 sCard + 3 / 4) * (T : ℝ) * Sfs +
        (5 / 2 : ℝ) * ((sCard : ℝ) - 1) * ((T : ℝ) * Sfs) =
        10 * ((sCard : ℝ) - 1) * (Real.logb 2 sCard + 1) * (T : ℝ) * Sfs := by ring
    linarith only [hsp_node, hcomb, hslack_mul, hident]
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_sum]
    have hpr_node : (∑ t : Fin T, (prFS t : ℝ)) + (sCard : ℝ) ^ 3 * (m : ℝ) + 1 ≤
        (T : ℝ) * Pfs := by
      have hsum_fs : ∑ t : Fin T, (prFS t : ℝ) ≤
          (T : ℝ) * (4 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9) := by
        calc ∑ t : Fin T, (prFS t : ℝ)
            ≤ ∑ _t : Fin T, (4 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9) :=
              Finset.sum_le_sum (fun t _ => hprFS t)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hS3m : (sCard : ℝ) ^ 3 * (m : ℝ) + 1 ≤
          (T : ℝ) * (10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9) := by
        have hS3 : (sCard : ℝ) ^ 3 ≤ (n : ℝ) ^ 9 :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_n 3).trans
            (pow_le_pow_right₀ (by linarith only [hn16]) (by omega))
        have hm8 : (m : ℝ) ≤ (m : ℝ) ^ 8 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 8 := pow_le_pow_right₀ hm1 (by omega)
        have h1 := mul_le_mul hS3 hm8 (by positivity) (by positivity)
        have hmn1 : (1 : ℝ) ≤ (m : ℝ) ^ 8 * (n : ℝ) ^ 9 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1)
            (one_le_pow₀ (by linarith only [hn16]))
        have hT1 := mul_le_mul_of_nonneg_right (by linarith only [hT_ge2] : (1 : ℝ) ≤ (T : ℝ))
          (by positivity : 0 ≤ (m : ℝ) ^ 8 * (n : ℝ) ^ 9)
        linarith only [h1, hmn1, hT1]
      dsimp only [Pfs]; linarith only [hsum_fs, hS3m]
    have hsum_card : (2 * (uCard : ℝ) - 3) + (2 * (outCard : ℝ) - 3) + 1 =
        2 * (sCard : ℝ) - 3 := by linarith only [hsum_r]
    have hrew : ((2 * (uCard : ℝ) - 3) * (T : ℝ) * Pfs) +
        ((2 * (outCard : ℝ) - 3) * (T : ℝ) * Pfs) + (T : ℝ) * Pfs =
        (2 * (sCard : ℝ) - 3) * (T : ℝ) * Pfs := by rw [← hsum_card]; ring
    linarith only [hpr_node, hprIn, hprOut, hrew]

private theorem buildCTree_spec {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (hn : 16 ≤ n)
    (S : Finset (L1 m)) (hS2 : 2 ≤ S.card) (hSn : S.card ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    CTreeSpec n S ε (buildCTree n S (Finset.card_pos.1 (by omega)) hε0) := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  set logN : ℝ := Real.logb 2 (n : ℝ)
  set logM : ℝ := Real.logb 2 (m : ℝ)
  set K : ℕ := detNNSFactor n ε
  set T : ℕ := centroidNumScales n ε
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogM_nn : 0 ≤ logM := Real.logb_nonneg (by norm_num) hm1
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogN_ge4 : (4 : ℝ) ≤ logN := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hn
  have hS2_r : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
  have hS_le_n : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
  have hlogS_ge1 : (1 : ℝ) ≤ Real.logb 2 (S.card : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
    norm_num; exact hS2
  have hεinv_gt1 : 1 < ε⁻¹ := one_lt_inv_iff₀.2 ⟨hε0, hε1⟩
  have hneps_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε0.le
  have hK32 : (32 : ℝ) ≤ (K : ℝ) := by exact_mod_cast detNNSFactor_ge_32 n ε
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by
    have : 2 ≤ T := by unfold T centroidNumScales; omega
    exact_mod_cast this
  have hbase_ge1 : (1 : ℝ) ≤ 1 + 1 / (2 * (n : ℝ)) := by
    have h0 : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (1 + 1 / (2 * (n : ℝ))) ^ S.card :=
    one_le_pow₀ hbase_ge1
  set Qfs : ℝ := 4 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * logN
  set Sfs : ℝ := 5 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN
  set Pfs : ℝ := 5 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9
  have hQfs_pos : 0 < Qfs := by positivity
  have hSfs_pos : 0 < Sfs := by positivity
  have hPfs_pos : 0 < Pfs := by positivity
  rw [buildCTree]
  by_cases hS16 : 16 ≤ S.card
  · simp only [hS16, ↓reduceDIte]
    set hex := exists_balanced_cluster_split S hS16
    set Rstar : ℝ := hex.choose
    set U : Finset (L1 m) := hex.choose_spec.choose
    have hprop := hex.choose_spec.choose_spec
    have hRstar_pos : 0 < Rstar := hprop.1
    have hU_sub : U ⊆ S := hprop.2.1
    have hU_lo : S.card ≤ 3 * U.card := hprop.2.2.1
    have hU_hi : 3 * U.card ≤ 2 * S.card := hprop.2.2.2.1
    have hsep : ∀ u ∈ U, ∀ v ∈ S \ U, Rstar ≤ dist u v := hprop.2.2.2.2.1
    have hdiam : ∀ u ∈ U, ∀ v ∈ U, dist u v ≤ (S.card : ℝ) * Rstar := hprop.2.2.2.2.2
    have hU_ne : U.Nonempty := Finset.card_pos.1 (by omega)
    set pU : L1 m := pickMem U hU_ne
    have hpU_U : pU ∈ U := pickMem_mem U hU_ne
    have hpU_S : pU ∈ S := hU_sub hpU_U
    set Sout : Finset (L1 m) := insert pU (S \ U)
    have hSout_sub : Sout ⊆ S := Finset.insert_subset hpU_S Finset.sdiff_subset
    have hSout_ne : Sout.Nonempty := ⟨pU, Finset.mem_insert_self _ _⟩
    have hpU_not : pU ∉ S \ U := fun h => (Finset.mem_sdiff.1 h).2 hpU_U
    have hU_le_S : U.card ≤ S.card := Finset.card_le_card hU_sub
    have hSout_card : Sout.card = S.card - U.card + 1 := by
      rw [Finset.card_insert_of_notMem hpU_not, Finset.card_sdiff_of_subset hU_sub]
    have hU_ge2 : 2 ≤ U.card := by omega
    have hSout_ge2 : 2 ≤ Sout.card := by omega
    have hU_lt : U.card < S.card := by omega
    have hSout_lt : Sout.card < S.card := by omega
    have hU_34 : 4 * U.card ≤ 3 * S.card := by omega
    have hSout_34 : 4 * Sout.card ≤ 3 * S.card := by omega
    have hT_pos : 0 < T := by unfold T centroidNumScales; omega
    set cFix : ℝ := 2 * (K : ℝ)
    set R0 : ℝ := Rstar / (4 * cFix)
    have hcFix_pos : 0 < cFix := by positivity
    have hR0_pos : 0 < R0 := div_pos hRstar_pos (by positivity)
    let fsDS : Fin T → L1FixedScaleANN S := fun t =>
      l1FixedScaleANN n S hSne (R := (2 : ℝ) ^ t.val * R0) hε0
    have hfs_spec : ∀ t : Fin T,
        (fsDS t).IsSound cFix ((2 : ℝ) ^ t.val * R0) ∧
        (∀ q : L1 m, (((fsDS t).query q).steps : ℝ) ≤
          3 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * logN) ∧
        ((fsDS t).space : ℝ) ≤
          4 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ * (S.card : ℝ) * (n : ℝ) ^ ε * logN ∧
        ((fsDS t).prepSteps : ℝ) ≤ 4 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9 := fun t =>
      l1FixedScaleANN_spec hm hn S hSne hSn (by positivity : 0 < (2 : ℝ) ^ t.val * R0) hε0 hε1
    have ihIn := buildCTree_spec hm n hn U hU_ge2 (hU_le_S.trans hSn) hε0 hε1
    have ihOut := buildCTree_spec hm n hn Sout hSout_ge2
      ((Finset.card_le_card hSout_sub).trans hSn) hε0 hε1
    -- Log drop for any child of size `≤ (3/4) * S.card`: `log_2(child) ≤ log_2(S) - 1/4`.
    have hlog_drop : ∀ k : ℕ, 2 ≤ k → 4 * k ≤ 3 * S.card →
        Real.logb 2 (k : ℝ) ≤ Real.logb 2 (S.card : ℝ) - 1 / 4 := by
      intro k hk2 hk34
      have hk_le : (k : ℝ) ≤ (3 / 4 : ℝ) * (S.card : ℝ) := by
        have : 4 * (k : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast hk34
        linarith
      have h1 : Real.logb 2 (k : ℝ) ≤ Real.logb 2 ((3 / 4 : ℝ) * (S.card : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hk_le
      rw [Real.logb_mul (by norm_num) (by linarith)] at h1
      have h34 : Real.logb 2 (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
        have hpow : ((3 / 4 : ℝ) ^ (4 : ℕ)) ≤ (2 : ℝ)⁻¹ := by norm_num
        have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
        rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at hlg
        linarith
      linarith
    have hlogU_drop := hlog_drop U.card hU_ge2 hU_34
    have hlogOut_drop := hlog_drop Sout.card hSout_ge2 hSout_34
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. `query_mem`
      intro q
      simp only [CTree.query, Timed.bind_val]
      split_ifs
      · exact hSout_sub (ihOut.query_mem q)
      · simp only [Timed.bind_val]
        split_ifs
        · exact hU_sub (ihIn.query_mem q)
        · exact hSout_sub (ihOut.query_mem q)
        · apply argminTimedL1_mem
          intro t ht
          obtain ⟨idx, _, rfl⟩ := List.mem_map.1 ht
          exact (fsDS idx).query_mem q
    · -- 2. `query_approx`
      intro q x hx
      simp only [CTree.query, Timed.bind_val]
      split_ifs with hfar
      · -- Branch 1: `4 * n^2 * Rstar < dist q pU`, recurse on `Sout`.
        rw [Timed.tick_val] at hfar
        have hfar' : 4 * (n : ℝ) ^ 2 * Rstar < dist q pU := hfar
        have hstep_out : ∃ z ∈ Sout, dist q z ≤ (1 + 1 / (2 * (n : ℝ))) * dist q x := by
          by_cases hxU : x ∈ U
          · refine ⟨pU, Finset.mem_insert_self _ _, ?_⟩
            have hxp : dist x pU ≤ (n : ℝ) * Rstar := by
              have h1 := hdiam x hxU pU hpU_U
              exact h1.trans (mul_le_mul_of_nonneg_right hS_le_n hRstar_pos.le)
            have htri : dist q pU ≤ dist q x + dist x pU := dist_triangle q x pU
            have hfrac : dist x pU ≤ dist q pU / (4 * (n : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]
              have h1 := mul_le_mul_of_nonneg_right hxp (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
              have h2 : (n : ℝ) * Rstar * (4 * (n : ℝ)) = 4 * (n : ℝ) ^ 2 * Rstar := by ring
              linarith only [h1, h2, hfar']
            have hcoef : (1 - 1 / (4 * (n : ℝ))) * dist q pU ≤ dist q x := by
              have h1 : dist q pU - dist q pU / (4 * (n : ℝ)) =
                  (1 - 1 / (4 * (n : ℝ))) * dist q pU := by ring
              linarith only [htri, hfrac, h1]
            have hprod_ge1 : (1 : ℝ) ≤ (1 + 1 / (2 * (n : ℝ))) * (1 - 1 / (4 * (n : ℝ))) := by
              have hident : (1 + 1 / (2 * (n : ℝ))) * (1 - 1 / (4 * (n : ℝ))) =
                  1 + (2 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) := by
                field_simp [hn_pos.ne']; ring
              rw [hident]
              have hnn : 0 ≤ (2 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) :=
                div_nonneg (by linarith only [hn16]) (by positivity)
              linarith only [hnn]
            calc dist q pU = 1 * dist q pU := (one_mul _).symm
              _ ≤ ((1 + 1 / (2 * (n : ℝ))) * (1 - 1 / (4 * (n : ℝ)))) * dist q pU :=
                  mul_le_mul_of_nonneg_right hprod_ge1 dist_nonneg
              _ = (1 + 1 / (2 * (n : ℝ))) * ((1 - 1 / (4 * (n : ℝ))) * dist q pU) := by ring
              _ ≤ (1 + 1 / (2 * (n : ℝ))) * dist q x :=
                  mul_le_mul_of_nonneg_left hcoef (by positivity)
          · refine ⟨x, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hx, hxU⟩), ?_⟩
            calc dist q x = 1 * dist q x := (one_mul _).symm
              _ ≤ (1 + 1 / (2 * (n : ℝ))) * dist q x :=
                  mul_le_mul_of_nonneg_right hbase_ge1 dist_nonneg
        obtain ⟨z, hz, hqz⟩ := hstep_out
        have hih := ihOut.query_approx q z hz
        have hpow_mono : (1 + 1 / (2 * (n : ℝ))) ^ (Sout.card + 1) ≤
            (1 + 1 / (2 * (n : ℝ))) ^ S.card :=
          pow_le_pow_right₀ hbase_ge1 (by omega)
        calc dist q ((buildCTree n Sout hSout_ne hε0).query q).val
            ≤ (1 + 1 / (2 * (n : ℝ))) ^ Sout.card * (4 * (K : ℝ)) * dist q z := hih
          _ ≤ (1 + 1 / (2 * (n : ℝ))) ^ Sout.card * (4 * (K : ℝ)) *
                ((1 + 1 / (2 * (n : ℝ))) * dist q x) :=
              mul_le_mul_of_nonneg_left hqz (by positivity)
          _ = (1 + 1 / (2 * (n : ℝ))) ^ (Sout.card + 1) * (4 * (K : ℝ)) * dist q x := by
              rw [pow_succ]; ring
          _ ≤ (1 + 1 / (2 * (n : ℝ))) ^ S.card * (4 * (K : ℝ)) * dist q x :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow_mono (by positivity)) dist_nonneg
      · rw [Timed.tick_val] at hfar
        simp only [Timed.bind_val]
        split_ifs with hclose hyU
        · -- Branch 2a-in: `dist q y0 ≤ Rstar / 4` and `y0 ∈ U`, recurse on `U`.
          set y0 := ((fsDS ⟨0, hT_pos⟩).query q).val
          have hpow_mono : (1 + 1 / (2 * (n : ℝ))) ^ U.card ≤
              (1 + 1 / (2 * (n : ℝ))) ^ S.card :=
            pow_le_pow_right₀ hbase_ge1 hU_le_S
          by_cases hxU : x ∈ U
          · exact (ihIn.query_approx q x hxU).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_mono (by positivity)) dist_nonneg)
          · have hx_sdiff : x ∈ S \ U := Finset.mem_sdiff.2 ⟨hx, hxU⟩
            have hyx : Rstar ≤ dist y0 x := hsep y0 hyU x hx_sdiff
            have htri : dist y0 x ≤ dist y0 q + dist q x := dist_triangle y0 q x
            rw [dist_comm y0 q] at htri
            have hclose' : dist q y0 ≤ Rstar / 4 := hclose
            have hqy_le : dist q y0 ≤ dist q x := by linarith only [hyx, htri, hclose', hRstar_pos]
            calc dist q ((buildCTree n U hU_ne hε0).query q).val
                ≤ (1 + 1 / (2 * (n : ℝ))) ^ U.card * (4 * (K : ℝ)) * dist q y0 :=
                  ihIn.query_approx q y0 hyU
              _ ≤ (1 + 1 / (2 * (n : ℝ))) ^ S.card * (4 * (K : ℝ)) * dist q x := by
                  have h1 := mul_le_mul_of_nonneg_left hqy_le
                    (by positivity : 0 ≤ (1 + 1 / (2 * (n : ℝ))) ^ U.card * (4 * (K : ℝ)))
                  exact h1.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpow_mono (by positivity)) dist_nonneg)
        · -- Branch 2a-out: `dist q y0 ≤ Rstar / 4` and `y0 ∉ U`, recurse on `Sout`.
          set y0 := ((fsDS ⟨0, hT_pos⟩).query q).val
          have hy0_S : y0 ∈ S := (fsDS ⟨0, hT_pos⟩).query_mem q
          have hy0_out : y0 ∈ Sout := Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hy0_S, hyU⟩)
          have hpow_mono : (1 + 1 / (2 * (n : ℝ))) ^ Sout.card ≤
              (1 + 1 / (2 * (n : ℝ))) ^ S.card :=
            pow_le_pow_right₀ hbase_ge1 (le_of_lt hSout_lt)
          by_cases hxU : x ∈ U
          · have hxy : Rstar ≤ dist x y0 := hsep x hxU y0 (Finset.mem_sdiff.2 ⟨hy0_S, hyU⟩)
            have htri : dist x y0 ≤ dist x q + dist q y0 := dist_triangle x q y0
            rw [dist_comm x q] at htri
            have hclose' : dist q y0 ≤ Rstar / 4 := hclose
            have hqy_le : dist q y0 ≤ dist q x := by linarith only [hxy, htri, hclose', hRstar_pos]
            calc dist q ((buildCTree n Sout hSout_ne hε0).query q).val
                ≤ (1 + 1 / (2 * (n : ℝ))) ^ Sout.card * (4 * (K : ℝ)) * dist q y0 :=
                  ihOut.query_approx q y0 hy0_out
              _ ≤ (1 + 1 / (2 * (n : ℝ))) ^ S.card * (4 * (K : ℝ)) * dist q x := by
                  have h1 := mul_le_mul_of_nonneg_left hqy_le
                    (by positivity : 0 ≤ (1 + 1 / (2 * (n : ℝ))) ^ Sout.card * (4 * (K : ℝ)))
                  exact h1.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpow_mono (by positivity)) dist_nonneg)
          · have hx_out : x ∈ Sout := Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hx, hxU⟩)
            exact (ihOut.query_approx q x hx_out).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_mono (by positivity)) dist_nonneg)
        · -- Branch 2b: `dist q pU ≤ 4 n^2 Rstar` and `dist q y0 > Rstar / 4`; query all `T` scales.
          push Not at hfar hclose
          have hfar' : dist q pU ≤ 4 * (n : ℝ) ^ 2 * Rstar := hfar
          have hclose' : Rstar / 4 < dist q ((fsDS ⟨0, hT_pos⟩).query q).val := hclose
          -- Pick the true nearest neighbor `xstar ∈ S` of `q`.
          obtain ⟨xstar, hxstar_S, hxstar_min⟩ :=
            Finset.exists_min_image S (fun z => dist q z) hSne
          have hxstar_le_x : dist q xstar ≤ dist q x := hxstar_min x hx
          have hxstar_le_pU : dist q xstar ≤ 4 * (n : ℝ) ^ 2 * Rstar :=
            (hxstar_min pU hpU_S).trans hfar'
          have hxstar_gt_R0 : R0 < dist q xstar := by
            by_contra hle
            push Not at hle
            have hsound0 := (hfs_spec ⟨0, hT_pos⟩).1 q xstar hxstar_S (by simpa using hle)
            have hval : cFix * ((2 : ℝ) ^ 0 * R0) = Rstar / 4 := by
              simp only [pow_zero, one_mul, R0]; field_simp [hcFix_pos.ne']
            rw [hval] at hsound0
            linarith only [hsound0, hclose']
          -- Show `dist q xstar ≤ 2^(T - 1) * R0`.
          have htop_ge : 4 * (n : ℝ) ^ 2 * Rstar ≤ (2 : ℝ) ^ (T - 1) * R0 := by
            have hclog : 32 * K * n ^ 2 ≤ 2 ^ Nat.clog 2 (32 * K * n ^ 2) :=
              Nat.le_pow_clog (by norm_num) _
            have hpow_le : (32 * K * n ^ 2 : ℝ) ≤ (2 : ℝ) ^ (T - 1) := by
              have h1 : ((32 * K * n ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (32 * K * n ^ 2) := by
                exact_mod_cast hclog
              have h2 : (2 : ℝ) ^ Nat.clog 2 (32 * K * n ^ 2) ≤ (2 : ℝ) ^ (T - 1) :=
                pow_le_pow_right₀ (by norm_num) (by unfold T centroidNumScales K; omega)
              push_cast at h1
              exact h1.trans h2
            have hident : 4 * (n : ℝ) ^ 2 * Rstar = (32 * (K : ℝ) * (n : ℝ) ^ 2) * R0 := by
              simp only [R0, cFix]; field_simp [(by positivity : (K : ℝ) ≠ 0)]; ring
            rw [hident]
            exact mul_le_mul_of_nonneg_right hpow_le hR0_pos.le
          have hcov_ne : (Finset.univ.filter (fun t : Fin T =>
              dist q xstar ≤ (2 : ℝ) ^ t.val * R0)).Nonempty :=
            ⟨⟨T - 1, by omega⟩, Finset.mem_filter.2
              ⟨Finset.mem_univ _, hxstar_le_pU.trans htop_ge⟩⟩
          set tstar : Fin T :=
            (Finset.univ.filter (fun t : Fin T => dist q xstar ≤ (2 : ℝ) ^ t.val * R0)).min' hcov_ne
          have htstar_le : dist q xstar ≤ (2 : ℝ) ^ tstar.val * R0 :=
            (Finset.mem_filter.1 (Finset.min'_mem _ hcov_ne)).2
          have htstar_pos : 1 ≤ tstar.val := by
            by_contra h0
            have hv : tstar.val = 0 := by omega
            rw [hv, pow_zero, one_mul] at htstar_le
            linarith only [hxstar_gt_R0, htstar_le]
          have hprev_lt : (2 : ℝ) ^ (tstar.val - 1) * R0 < dist q xstar := by
            by_contra hle
            push Not at hle
            let tp : Fin T := ⟨tstar.val - 1, by omega⟩
            have hmem_p : tp ∈ Finset.univ.filter (fun t : Fin T =>
                dist q xstar ≤ (2 : ℝ) ^ t.val * R0) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
            have hmin := Finset.min'_le _ tp hmem_p
            have : tstar.val ≤ tp.val := hmin
            dsimp only [tp] at this
            omega
          have h2scale : (2 : ℝ) ^ tstar.val * R0 = 2 * ((2 : ℝ) ^ (tstar.val - 1) * R0) := by
            have hpow : (2 : ℝ) ^ tstar.val = 2 * (2 : ℝ) ^ (tstar.val - 1) := by
              conv_lhs => rw [show tstar.val = (tstar.val - 1) + 1 by omega, pow_succ, mul_comm]
            rw [hpow]; ring
          have hsound_t := (hfs_spec tstar).1 q xstar hxstar_S htstar_le
          have hbest_le := argminTimedL1_le q
            ((List.finRange T).map (fun t => (fsDS t).query q))
            (List.length_pos_iff_ne_nil.1 (by simp [hT_pos]))
            ((fsDS tstar).query q) (List.mem_map.2 ⟨tstar, List.mem_finRange tstar, rfl⟩)
          have hdist_2c : dist q ((fsDS tstar).query q).val ≤ (4 * (K : ℝ)) * dist q x :=
            calc dist q ((fsDS tstar).query q).val
                ≤ cFix * ((2 : ℝ) ^ tstar.val * R0) := hsound_t
              _ = (4 * (K : ℝ)) * ((2 : ℝ) ^ (tstar.val - 1) * R0) := by
                  rw [h2scale]; simp only [cFix]; ring
              _ ≤ (4 * (K : ℝ)) * dist q xstar :=
                  mul_le_mul_of_nonneg_left hprev_lt.le (by positivity)
              _ ≤ (4 * (K : ℝ)) * dist q x :=
                  mul_le_mul_of_nonneg_left hxstar_le_x (by positivity)
          have h1_le : (4 * (K : ℝ)) * dist q x ≤
              (1 + 1 / (2 * (n : ℝ))) ^ S.card * (4 * (K : ℝ)) * dist q x := by
            have h1 := mul_le_mul_of_nonneg_right hpow_ge1 (by positivity : (0 : ℝ) ≤ 4 * (K : ℝ))
            rw [one_mul] at h1
            exact mul_le_mul_of_nonneg_right h1 dist_nonneg
          exact hbest_le.trans (hdist_2c.trans h1_le)
    · -- 3. `query_steps_le`
      intro q
      simp only [CTree.query, Timed.bind_steps, Timed.tick_steps]
      have hsmall_m : (m : ℝ) + 1 ≤ 5 * 10 ^ 6 * (m : ℝ) ^ 7 * (logM + 1) * logN := by
        have hm7 : (m : ℝ) ≤ (m : ℝ) ^ 7 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 7 := pow_le_pow_right₀ hm1 (by omega)
        have h1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) ^ 7 := by linarith only [hm1, hm7]
        have h2 : (1 : ℝ) ≤ (logM + 1) * logN :=
          one_le_mul_of_one_le_of_one_le (by linarith only [hlogM_nn])
            (by linarith only [hlogN_ge4])
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have hpos : 0 ≤ (m : ℝ) ^ 7 * (logM + 1) * logN := by positivity
        linarith only [h3, hpos]
      have hmQ : (m : ℝ) + 1 ≤ Qfs := by
        have hpos : 0 ≤ (m : ℝ) ^ 7 * (logM + 1) * logN := by positivity
        dsimp only [Qfs]; linarith only [hsmall_m, hpos]
      split_ifs
      · -- Branch 1: `m + 1 + outC.steps ≤ (4 log S + T + 2) * Qfs`
        have hih := ihOut.query_steps_le q
        have hdrop : (m : ℝ) + 1 + (4 * Real.logb 2 Sout.card + (T : ℝ) + 2) * Qfs ≤
            (4 * Real.logb 2 S.card + (T : ℝ) + 2) * Qfs := by
          have hdiff := mul_le_mul_of_nonneg_right hlogOut_drop hQfs_pos.le
          linarith only [hmQ, hdiff]
        push_cast
        linarith only [hih, hdrop]
      · simp only [Timed.bind_steps]
        split_ifs
        · -- Branch 2a-in: `m + 1 + fs0.steps + inC.steps`
          have hih := ihIn.query_steps_le q
          have hfs0 := (hfs_spec ⟨0, hT_pos⟩).2.1 q
          have hstep1 : (m : ℝ) + 1 + (((fsDS ⟨0, hT_pos⟩).query q).steps : ℝ) ≤ Qfs := by
            have hpos : 0 ≤ (m : ℝ) ^ 7 * (logM + 1) * logN := by positivity
            dsimp only [Qfs]; linarith only [hsmall_m, hfs0, hpos]
          have hdiff := mul_le_mul_of_nonneg_right hlogU_drop hQfs_pos.le
          push_cast
          linarith only [hih, hstep1, hdiff]
        · -- Branch 2a-out: `m + 1 + fs0.steps + outC.steps`
          have hih := ihOut.query_steps_le q
          have hfs0 := (hfs_spec ⟨0, hT_pos⟩).2.1 q
          have hstep1 : (m : ℝ) + 1 + (((fsDS ⟨0, hT_pos⟩).query q).steps : ℝ) ≤ Qfs := by
            have hpos : 0 ≤ (m : ℝ) ^ 7 * (logM + 1) * logN := by positivity
            dsimp only [Qfs]; linarith only [hsmall_m, hfs0, hpos]
          have hdiff := mul_le_mul_of_nonneg_right hlogOut_drop hQfs_pos.le
          push_cast
          linarith only [hih, hstep1, hdiff]
        · -- Branch 2b: `m + 1 + fs0.steps + argmin(T scales)`
          set B : ℕ := Nat.floor (3 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * logN)
          have harg := (argminTimedL1_steps_le q B
            ((List.finRange T).map (fun t => (fsDS t).query q))
            (List.length_pos_iff_ne_nil.1 (by simp [hT_pos]))
            (fun x hx => by
              obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
              exact Nat.le_floor ((hfs_spec t).2.1 q))).trans_eq
            (by rw [List.length_map, List.length_finRange])
          have harg_r := (Nat.cast_le (α := ℝ)).2 harg
          push_cast at harg_r
          have hB_le : (B : ℝ) + 2 * (m : ℝ) + 1 ≤ Qfs := by
            have hfl : (B : ℝ) ≤ 3 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * logN :=
              Nat.floor_le (by positivity)
            dsimp only [Qfs]; linarith only [hfl, hsmall_m]
          have harg_Q := harg_r.trans (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg T))
          have hfs0 := (hfs_spec ⟨0, hT_pos⟩).2.1 q
          have hhead : (m : ℝ) + 1 + (((fsDS ⟨0, hT_pos⟩).query q).steps : ℝ) ≤ Qfs := by
            have hpos : 0 ≤ (m : ℝ) ^ 7 * (logM + 1) * logN := by positivity
            dsimp only [Qfs]; linarith only [hsmall_m, hfs0, hpos]
          have hlogS_Q := mul_le_mul_of_nonneg_right hlogS_ge1 hQfs_pos.le
          push_cast
          linarith only [harg_Q, hhead, hlogS_Q, hQfs_pos]
    · -- 4. `space_le`
      exact (buildCTree_step_space_prep hm hn (by unfold T centroidNumScales; omega) hS2 hSn
        hU_ge2 hSout_ge2 (by omega) hε0 hε1 hlogU_drop hlogOut_drop
        (fun t => (fsDS t).space) (fun t => (fsDS t).prepSteps)
        (fun t => (hfs_spec t).2.2.1) (fun t => (hfs_spec t).2.2.2)
        ihIn.space_le ihOut.space_le ihIn.prep_le ihOut.prep_le).1
    · -- 5. `prep_le`
      exact (buildCTree_step_space_prep hm hn (by unfold T centroidNumScales; omega) hS2 hSn
        hU_ge2 hSout_ge2 (by omega) hε0 hε1 hlogU_drop hlogOut_drop
        (fun t => (fsDS t).space) (fun t => (fsDS t).prepSteps)
        (fun t => (hfs_spec t).2.2.1) (fun t => (hfs_spec t).2.2.2)
        ihIn.space_le ihOut.space_le ihIn.prep_le ihOut.prep_le).2
  · -- Base case: `2 ≤ S.card < 16` (leaf brute-force scan).
    simp only [hS16, ↓reduceDIte]
    have hS15 : S.card ≤ 15 := by omega
    have hS15_r : (S.card : ℝ) ≤ 15 := by exact_mod_cast hS15
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q
      simp only [CTree.query]
      apply argminTimedL1_mem
      intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact Finset.mem_toList.1 hp
    · intro q x hx
      simp only [CTree.query]
      have hmem : Timed.tick (m + 1) x ∈ S.toList.map (fun p => Timed.tick (m + 1) p) :=
        List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩
      have hle := argminTimedL1_le q _ (by simp [hSne.ne_empty]) _ hmem
      simp only [Timed.tick_val] at hle
      have hfac : (1 : ℝ) ≤ (1 + 1 / (2 * (n : ℝ))) ^ S.card * (4 * (K : ℝ)) := by nlinarith
      exact hle.trans (by
        calc dist q x = 1 * dist q x := (one_mul _).symm
          _ ≤ ((1 + 1 / (2 * (n : ℝ))) ^ S.card * (4 * (K : ℝ))) * dist q x :=
              mul_le_mul_of_nonneg_right hfac dist_nonneg)
    · intro q
      simp only [CTree.query]
      have hst := (argminTimedL1_steps_le q (m + 1)
        (S.toList.map (fun p => Timed.tick (m + 1) p))
        (by simp [hSne.ne_empty])
        (fun t ht => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 ht; simp)).trans_eq
        (by rw [List.length_map, Finset.length_toList])
      have hst_r := (Nat.cast_le (α := ℝ)).2 hst
      push_cast at hst_r
      have hm7 : (m : ℝ) ≤ (m : ℝ) ^ 7 := by
        calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (m : ℝ) ^ 7 := pow_le_pow_right₀ hm1 (by omega)
      have h1a : (S.card : ℝ) * (3 * (m : ℝ) + 2) ≤ 15 * (5 * (m : ℝ) ^ 7) :=
        mul_le_mul hS15_r (by linarith only [hm1, hm7]) (by positivity) (by positivity)
      have h1 : (S.card : ℝ) * ((m : ℝ) + 1 + 2 * (m : ℝ) + 1) ≤ 75 * (m : ℝ) ^ 7 := by
        linarith only [h1a]
      have h2 : 75 * (m : ℝ) ^ 7 ≤ Qfs := by
        have hfac : (1 : ℝ) ≤ (logM + 1) * logN :=
          one_le_mul_of_one_le_of_one_le (by linarith only [hlogM_nn])
            (by linarith only [hlogN_ge4])
        have h3 := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ 75 * (m : ℝ) ^ 7)
        have hpos : 0 ≤ (m : ℝ) ^ 7 * (logM + 1) * logN := by positivity
        dsimp only [Qfs]; linarith only [h3, hpos]
      have hcoef : (1 : ℝ) ≤ 4 * Real.logb 2 S.card + (T : ℝ) + 2 := by
        linarith only [hlogS_ge1, hT_ge2]
      have hQ1 : Qfs ≤ (4 * Real.logb 2 S.card + (T : ℝ) + 2) * Qfs :=
        le_mul_of_one_le_left hQfs_pos.le hcoef
      exact hst_r.trans (h1.trans (h2.trans hQ1))
    · simp only [CTree.space, Finset.length_toList, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hm7 : (m : ℝ) ≤ (m : ℝ) ^ 7 := by
        calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (m : ℝ) ^ 7 := pow_le_pow_right₀ hm1 (by omega)
      have h1a : (S.card : ℝ) * (m : ℝ) ≤ 15 * (m : ℝ) ^ 7 :=
        mul_le_mul hS15_r hm7 (by positivity) (by positivity)
      have h1 : (S.card : ℝ) * (m : ℝ) + 1 ≤ 16 * (m : ℝ) ^ 7 := by
        linarith only [h1a, hm1, hm7]
      have h2 : 16 * (m : ℝ) ^ 7 ≤ Sfs := by
        have ha : (1 : ℝ) ≤ (logM + 1) * ε⁻¹ :=
          one_le_mul_of_one_le_of_one_le (by linarith only [hlogM_nn]) (le_of_lt hεinv_gt1)
        have hb : (1 : ℝ) ≤ (n : ℝ) ^ ε * logN :=
          one_le_mul_of_one_le_of_one_le hneps_ge1 (by linarith only [hlogN_ge4])
        have hfac : (1 : ℝ) ≤ (logM + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN := by
          have := one_le_mul_of_one_le_of_one_le ha hb
          linarith only [this]
        have h3 := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ 16 * (m : ℝ) ^ 7)
        have hpos : 0 ≤ (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN := by positivity
        dsimp only [Sfs]; linarith only [h3, hpos]
      have hcoef : (1 : ℝ) ≤ 10 * ((S.card : ℝ) - 1) * (Real.logb 2 S.card + 1) * (T : ℝ) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith only [hS2_r]) (by linarith only [hlogS_ge1]))
          (by linarith only [hT_ge2])
      exact (h1.trans h2).trans (le_mul_of_one_le_left hSfs_pos.le hcoef)
    · simp only [CTree.prepSteps, Finset.length_toList, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hm8 : (m : ℝ) ≤ (m : ℝ) ^ 8 := by
        calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (m : ℝ) ^ 8 := pow_le_pow_right₀ hm1 (by omega)
      have hn9 : (1 : ℝ) ≤ (n : ℝ) ^ 9 := one_le_pow₀ (by linarith only [hn16])
      have h1a : (S.card : ℝ) * (m : ℝ) ≤ 15 * (m : ℝ) ^ 8 :=
        mul_le_mul hS15_r hm8 (by positivity) (by positivity)
      have h1b : (S.card : ℝ) * (m : ℝ) + 1 ≤ 16 * (m : ℝ) ^ 8 := by
        linarith only [h1a, hm1, hm8]
      have h1c : (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 8 * (n : ℝ) ^ 9 :=
        le_mul_of_one_le_right (by positivity) hn9
      have h1 : (S.card : ℝ) * (m : ℝ) + 1 ≤ Pfs := by
        have hpos : 0 ≤ (m : ℝ) ^ 8 * (n : ℝ) ^ 9 := by positivity
        dsimp only [Pfs]; linarith only [h1b, h1c, hpos]
      have hcoef : (1 : ℝ) ≤ (2 * (S.card : ℝ) - 3) * (T : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hS2_r]) (by linarith only [hT_ge2])
      exact h1.trans (le_mul_of_one_le_left hPfs_pos.le hcoef)
termination_by S.card
decreasing_by
  · exact hU_lt
  · exact hSout_lt

/-! ### Theorem 3.2 in $\ell_1^d$ and $\ell_2^d$ (`main.tex:1235-1248`) -/

/-- Unconditional membership invariant of `buildCTree` (no dimension or `ε < 1` requirement). -/
private theorem buildCTree_query_mem {d : ℕ} (n : ℕ) (S : Finset (L1 d)) (hSne : S.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∀ q : L1 d, ((buildCTree n S hSne hε0).query q).val ∈ S := by
  classical
  intro q
  rw [buildCTree]
  by_cases hS16 : 16 ≤ S.card
  · simp only [hS16, ↓reduceDIte, CTree.query, Timed.bind_val]
    set hex := exists_balanced_cluster_split S hS16
    set U := hex.choose_spec.choose
    have hU_sub : U ⊆ S := hex.choose_spec.choose_spec.2.1
    have hU_lo : S.card ≤ 3 * U.card := hex.choose_spec.choose_spec.2.2.1
    have hU_hi : 3 * U.card ≤ 2 * S.card := hex.choose_spec.choose_spec.2.2.2.1
    have hU_ne : U.Nonempty := Finset.card_pos.1 (by omega)
    set Sout := insert (pickMem U hU_ne) (S \ U)
    have hSout_sub : Sout ⊆ S :=
      Finset.insert_subset (hU_sub (pickMem_mem U hU_ne)) Finset.sdiff_subset
    have hU_lt : U.card < S.card := by omega
    have hSout_lt : Sout.card < S.card := by
      have hpU_not : pickMem U hU_ne ∉ S \ U := fun h =>
        (Finset.mem_sdiff.1 h).2 (pickMem_mem U hU_ne)
      rw [Finset.card_insert_of_notMem hpU_not, Finset.card_sdiff_of_subset hU_sub]
      have := Finset.card_le_card hU_sub; omega
    split_ifs
    · exact hSout_sub (buildCTree_query_mem n Sout (Finset.insert_nonempty _ _) hε0 q)
    · simp only [Timed.bind_val]
      split_ifs
      · exact hU_sub (buildCTree_query_mem n U hU_ne hε0 q)
      · exact hSout_sub (buildCTree_query_mem n Sout (Finset.insert_nonempty _ _) hε0 q)
      · apply argminTimedL1_mem
        intro t ht
        obtain ⟨idx, _, rfl⟩ := List.mem_map.1 ht
        exact (l1FixedScaleANN n S hSne hε0).query_mem q
  · simp only [hS16, ↓reduceDIte, CTree.query]
    apply argminTimedL1_mem
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    exact Finset.mem_toList.1 hp
termination_by S.card
decreasing_by
  · exact hSout_lt
  · exact hU_lt
  · exact hSout_lt

/-- Deterministic $O(\epsilon^{-2}\log\log n)$-ANN data structure for $n$-point datasets in
$\ell_1^d$ ($d \ge 1$, $n \ge 16$, $0 < \epsilon < 1$, `thm:deterministic-nns`,
`main.tex:1235-1248`). -/
noncomputable def l1DetANN {d : ℕ} (P : Finset (L1 d)) (hP : 16 ≤ P.card)
    {ε : ℝ} (hε0 : 0 < ε) : DetANN P :=
  let hPne : P.Nonempty := Finset.card_pos.1 (by omega)
  let tree := buildCTree P.card P hPne hε0
  { space := tree.space
    prepSteps := tree.prepSteps
    query := tree.query
    query_mem := buildCTree_query_mem P.card P hPne hε0 }

/-- Theorem 3.2 (`thm:deterministic-nns`, `main.tex:1235-1248`) for $\ell_1^d$:
for every $0 < \epsilon < 1$, `l1DetANN` is a deterministic $O(\epsilon^{-2}\log\log n)$-ANN for
$n$-point datasets ($n \ge 16$) in $\ell_1^d$ ($d \ge 1$), achieving:
- approximation factor at most $1.3 \cdot 10^7 \epsilon^{-2} \log_2 \log_2 n$,
- query time at most $10^9 d^7 (\log_2 d + 1) (\log_2 n)^2 = \mathrm{poly}(d \log n)$,
- space at most $10^{10} d^7 (\log_2 d + 1) \epsilon^{-1} n^{1+\epsilon} (\log_2 n)^3 =
  \tilde{O}(\epsilon^{-1} n^{1+\epsilon} \cdot \mathrm{poly}(d))$, and
- preprocessing time at most $10^{12} d^8 n^{11} = \mathrm{poly}(n d)$. -/
theorem thm_deterministic_nns_l1 {d : ℕ} (hd : 1 ≤ d) (P : Finset (L1 d)) (hP : 16 ≤ P.card)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ds := l1DetANN P hP hε0
    let logN := Real.logb 2 (P.card : ℝ)
    let logLogN := Real.logb 2 logN
    ds.IsApprox (13 * 10 ^ 6 * ε⁻¹ ^ 2 * logLogN) ∧
    (∀ q : L1 d, ((ds.query q).steps : ℝ) ≤
      10 ^ 9 * (d : ℝ) ^ 7 * (Real.logb 2 d + 1) * logN ^ 2) ∧
    (ds.space : ℝ) ≤
      10 ^ 10 * (d : ℝ) ^ 7 * (Real.logb 2 d + 1) * ε⁻¹ * (P.card : ℝ) ^ (1 + ε) * logN ^ 3 ∧
    (ds.prepSteps : ℝ) ≤
      10 ^ 12 * (d : ℝ) ^ 8 * (P.card : ℝ) ^ 11 := by
  set n : ℕ := P.card
  set logN : ℝ := Real.logb 2 (n : ℝ)
  set logLogN : ℝ := Real.logb 2 logN
  set logD : ℝ := Real.logb 2 (d : ℝ)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogD_nn : 0 ≤ logD := Real.logb_nonneg (by norm_num) hd1
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hP
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogN_ge4 : (4 : ℝ) ≤ logN := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hP
  have hlogN_le_half_n : logN ≤ (n : ℝ) / 2 := by
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : Real.log ((n : ℝ) / 4) ≤ (n : ℝ) / 4 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hn_pos.ne' (by norm_num)] at h1
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hlog4] at h1
    change Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 2
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [Real.log_two_lt_d9]
  have hT_le : (centroidNumScales n ε : ℝ) ≤ 12 * logN := centroidNumScales_le hP hε0
  have hspec := buildCTree_spec hd n hP P (by omega) le_rfl hε0 hε1
  have hexp_half : (1 + 1 / (2 * (n : ℝ))) ^ n ≤ 2 := by
    have h1 : (1 + 1 / (2 * (n : ℝ))) ^ n ≤ Real.exp (1 / (2 * (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (2 * (n : ℝ)))]) n
    rw [← Real.exp_nat_mul] at h1
    have hmul : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hn_pos.ne']
    rw [hmul] at h1
    have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact h1.trans he12
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Approximation
    rw [DetANN.isApprox_iff]
    intro q x hx
    have hq := hspec.query_approx q x hx
    have hK := detNNSFactor_le_eps hP hε0 hε1
    have hfac : (1 + 1 / (2 * (n : ℝ))) ^ n * (4 * (detNNSFactor n ε : ℝ)) ≤
        13 * 10 ^ 6 * ε⁻¹ ^ 2 * logLogN := by
      have h1 := mul_le_mul hexp_half (by linarith : 4 * (detNNSFactor n ε : ℝ) ≤
        6400000 * ε⁻¹ ^ 2 * logLogN) (by positivity) (by norm_num)
      have hpos : 0 ≤ ε⁻¹ ^ 2 * logLogN := by
        have : (2 : ℝ) ≤ logLogN := by
          rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
          norm_num; exact hlogN_ge4
        positivity
      linarith
    exact hq.trans (mul_le_mul_of_nonneg_right hfac dist_nonneg)
  · -- Query time
    intro q
    have hq := hspec.query_steps_le q
    have hcoef : 4 * logN + (centroidNumScales n ε : ℝ) + 2 ≤ 17 * logN := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (by positivity : 0 ≤ 4 * 10 ^ 7 * (d : ℝ) ^ 7 * (logD + 1) * logN)
    have hpos : 0 ≤ (d : ℝ) ^ 7 * (logD + 1) * logN ^ 2 := by positivity
    calc ((l1DetANN P hP hε0).query q).steps
        ≤ (4 * logN + (centroidNumScales n ε : ℝ) + 2) *
            (4 * 10 ^ 7 * (d : ℝ) ^ 7 * (logD + 1) * logN) := hq
      _ ≤ (17 * logN) * (4 * 10 ^ 7 * (d : ℝ) ^ 7 * (logD + 1) * logN) := hmul
      _ = 68 * 10 ^ 7 * (d : ℝ) ^ 7 * (logD + 1) * logN ^ 2 := by ring
      _ ≤ 10 ^ 9 * (d : ℝ) ^ 7 * (logD + 1) * logN ^ 2 := by linarith
  · -- Space
    have hs := hspec.space_le
    have h1 : 10 * ((n : ℝ) - 1) * (logN + 1) * (centroidNumScales n ε : ℝ) ≤
        200 * (n : ℝ) * logN ^ 2 := by
      have ha : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
      have hb : logN + 1 ≤ (5 / 4 : ℝ) * logN := by linarith
      have hc := mul_le_mul (mul_le_mul ha hb (by positivity) hn_pos.le) hT_le
        (by positivity) (by positivity)
      have hpos : 0 ≤ (n : ℝ) * logN ^ 2 := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ 5 * 10 ^ 7 * (d : ℝ) ^ 7 * (logD + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN)
    have hrpow : (n : ℝ) * (n : ℝ) ^ ε = (n : ℝ) ^ (1 + ε) := by
      rw [add_comm, Real.rpow_add_one hn_pos.ne', mul_comm]
    calc ((l1DetANN P hP hε0).space : ℝ)
        ≤ 10 * ((n : ℝ) - 1) * (logN + 1) * (centroidNumScales n ε : ℝ) *
            (5 * 10 ^ 7 * (d : ℝ) ^ 7 * (logD + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN) := hs
      _ ≤ (200 * (n : ℝ) * logN ^ 2) *
            (5 * 10 ^ 7 * (d : ℝ) ^ 7 * (logD + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN) := hmul
      _ = 10 ^ 10 * (d : ℝ) ^ 7 * (logD + 1) * ε⁻¹ * ((n : ℝ) * (n : ℝ) ^ ε) * logN ^ 3 := by
            ring
      _ = 10 ^ 10 * (d : ℝ) ^ 7 * (logD + 1) * ε⁻¹ * (n : ℝ) ^ (1 + ε) * logN ^ 3 := by
            rw [hrpow]
  · -- Preprocessing time
    have hp := hspec.prep_le
    have h1 : (2 * (n : ℝ) - 3) * (centroidNumScales n ε : ℝ) ≤ 20 * (n : ℝ) ^ 2 := by
      have ha : 2 * (n : ℝ) - 3 ≤ 2 * (n : ℝ) := by linarith
      have hb : (centroidNumScales n ε : ℝ) ≤ 10 * (n : ℝ) := by linarith
      have := mul_le_mul ha hb (by positivity) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ 5 * 10 ^ 10 * (d : ℝ) ^ 8 * (n : ℝ) ^ 9)
    calc ((l1DetANN P hP hε0).prepSteps : ℝ)
        ≤ (2 * (n : ℝ) - 3) * (centroidNumScales n ε : ℝ) *
            (5 * 10 ^ 10 * (d : ℝ) ^ 8 * (n : ℝ) ^ 9) := hp
      _ ≤ (20 * (n : ℝ) ^ 2) * (5 * 10 ^ 10 * (d : ℝ) ^ 8 * (n : ℝ) ^ 9) := hmul
      _ = 10 ^ 12 * (d : ℝ) ^ 8 * (n : ℝ) ^ 11 := by ring

private theorem l2ToL1Embed_injective (d : ℕ) : Function.Injective (l2ToL1Embed d) := by
  intro x y hxy
  have hlow := (l2ToL1Embed_distortion d x y).1
  rw [hxy, dist_self] at hlow
  have h0 : dist x y ≤ 0 := by
    have := (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))).1 hlow
    linarith
  exact dist_eq_zero.1 (le_antisymm h0 dist_nonneg)

/-- Deterministic $O(\epsilon^{-2}\log\log n)$-ANN data structure for $n$-point datasets in
$\ell_2^d$ ($d \ge 1$, $n \ge 16$, $0 < \epsilon < 1$, `thm:deterministic-nns`,
`main.tex:1235-1248`), obtained by composing the explicit deterministic $\sqrt{3}$-distortion
embedding $\ell_2^d \hookrightarrow \ell_1^{O(d^4)}$ (`l2ToL1Embed`) with `l1DetANN`. -/
noncomputable def l2DetANN {d : ℕ} (P : Finset (L2 d)) (hP : 16 ≤ P.card)
    {ε : ℝ} (hε0 : 0 < ε) : DetANN P := by
  classical
  let m := l2ToL1Dim d
  let Φ : L2 d → L1 m := l2ToL1Embed d
  let Q : Finset (L1 m) := P.image Φ
  have hQ_card : Q.card = P.card := Finset.card_image_of_injective P (l2ToL1Embed_injective d)
  have hQ16 : 16 ≤ Q.card := hQ_card ▸ hP
  have hPne : P.Nonempty := Finset.card_pos.1 (by omega)
  let ds1 := l1DetANN Q hQ16 hε0
  let invΦ : L1 m → L2 d := fun z =>
    if hz : z ∈ Q then (Finset.mem_image.1 hz).choose else pickMem P hPne
  exact
    { space := ds1.space + P.card * d
      prepSteps := ds1.prepSteps + P.card * m * d + 1
      query := fun q =>
        Timed.bind (Timed.tick (m * d + 1) (Φ q)) (fun zq =>
          Timed.bind (ds1.query zq) (fun ans =>
            Timed.tick (d + 1) (invΦ ans)))
      query_mem := fun q => by
        simp only [Timed.bind_val, Timed.tick_val, invΦ]
        split_ifs with hz
        · exact (Finset.mem_image.1 hz).choose_spec.1
        · exact pickMem_mem P hPne }

/-- Theorem 3.2 (`thm:deterministic-nns`, `main.tex:1235-1248`) for $\ell_2^d$:
for every $0 < \epsilon < 1$, `l2DetANN` is a deterministic $O(\epsilon^{-2}\log\log n)$-ANN for
$n$-point datasets ($n \ge 16$) in $\ell_2^d$ ($d \ge 1$), achieving:
- approximation factor at most $2.6 \cdot 10^7 \epsilon^{-2} \log_2 \log_2 n$,
- query time at most $10^{28} d^{28} (\log_2 d + 1) (\log_2 n)^2 = \mathrm{poly}(d \log n)$,
- space at most $10^{29} d^{28} (\log_2 d + 1) \epsilon^{-1} n^{1+\epsilon} (\log_2 n)^3 =
  \tilde{O}(\epsilon^{-1} n^{1+\epsilon} \cdot \mathrm{poly}(d))$, and
- preprocessing time at most $10^{32} d^{32} n^{11} = \mathrm{poly}(n d)$. -/
theorem thm_deterministic_nns_l2 {d : ℕ} (hd : 1 ≤ d) (P : Finset (L2 d)) (hP : 16 ≤ P.card)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ds := l2DetANN P hP hε0
    let logN := Real.logb 2 (P.card : ℝ)
    let logLogN := Real.logb 2 logN
    ds.IsApprox (26 * 10 ^ 6 * ε⁻¹ ^ 2 * logLogN) ∧
    (∀ q : L2 d, ((ds.query q).steps : ℝ) ≤
      10 ^ 28 * (d : ℝ) ^ 28 * (Real.logb 2 d + 1) * logN ^ 2) ∧
    (ds.space : ℝ) ≤
      10 ^ 29 * (d : ℝ) ^ 28 * (Real.logb 2 d + 1) * ε⁻¹ * (P.card : ℝ) ^ (1 + ε) * logN ^ 3 ∧
    (ds.prepSteps : ℝ) ≤
      10 ^ 32 * (d : ℝ) ^ 32 * (P.card : ℝ) ^ 11 := by
  classical
  set n : ℕ := P.card
  set m : ℕ := l2ToL1Dim d
  set Φ : L2 d → L1 m := l2ToL1Embed d
  set logN : ℝ := Real.logb 2 (n : ℝ)
  set logLogN : ℝ := Real.logb 2 logN
  set logD : ℝ := Real.logb 2 (d : ℝ)
  have hm_pos : 1 ≤ m := l2ToL1Dim_pos d
  have hm_le : m ≤ 256 * d ^ 4 := l2ToL1Dim_le hd
  have hm_le_r : (m : ℝ) ≤ 256 * (d : ℝ) ^ 4 := by exact_mod_cast hm_le
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogD_nn : 0 ≤ logD := Real.logb_nonneg (by norm_num) hd1
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hP
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogN_ge4 : (4 : ℝ) ≤ logN := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hP
  have hlogM_le : Real.logb 2 m + 1 ≤ 9 * (logD + 1) := by
    have h1 : Real.logb 2 m ≤ Real.logb 2 (256 * (d : ℝ) ^ 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hm_le_r
    have h2 : Real.logb 2 (256 * (d : ℝ) ^ 4) = 8 + 4 * logD := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
      have h256 : Real.logb 2 (256 : ℝ) = 8 := by
        rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num
      rw [h256]; ring
    linarith
  have hm7 : (m : ℝ) ^ 7 ≤ 256 ^ 7 * (d : ℝ) ^ 28 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_r 7
    simpa [mul_pow, ← pow_mul] using h
  have hm8 : (m : ℝ) ^ 8 ≤ 256 ^ 8 * (d : ℝ) ^ 32 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_r 8
    simpa [mul_pow, ← pow_mul] using h
  have hΦ_inj : Function.Injective Φ := l2ToL1Embed_injective d
  set Q : Finset (L1 m) := P.image Φ
  have hQ_card : Q.card = n := Finset.card_image_of_injective P hΦ_inj
  have hQ16 : 16 ≤ Q.card := hQ_card ▸ hP
  obtain ⟨happrox1, hquery1, hspace1, hprep1⟩ := thm_deterministic_nns_l1 hm_pos Q hQ16 hε0 hε1
  rw [hQ_card] at happrox1 hquery1 hspace1 hprep1
  unfold l2DetANN
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Approximation: `√3 * 13e6 ≤ 26e6`
    rw [DetANN.isApprox_iff]
    intro q x hx
    simp only [Timed.bind_val, Timed.tick_val]
    split_ifs with hans_mem
    swap
    · exact absurd ((l1DetANN Q hQ16 hε0).query_mem (Φ q)) hans_mem
    set ans := ((l1DetANN Q hQ16 hε0).query (Φ q)).val
    set y : L2 d := (Finset.mem_image.1 hans_mem).choose
    have hy_eq : Φ y = ans := (Finset.mem_image.1 hans_mem).choose_spec.2
    have hdist_l1 := (DetANN.isApprox_iff.1 happrox1) (Φ q) (Φ x)
      (Finset.mem_image.2 ⟨x, hx, rfl⟩)
    rw [show ((l1DetANN Q hQ16 hε0).query (Φ q)).val = Φ y from hy_eq.symm] at hdist_l1
    have hlow := (l2ToL1Embed_distortion d q y).1
    have hhi := (l2ToL1Embed_distortion d q x).2
    have hsq3_le : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hq_le : dist q y ≤ Real.sqrt 3 * dist (Φ q) (Φ y) := by
      have := (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))).1 hlow
      linarith
    have hlogLog_pos : 0 < logLogN := by
      have : (2 : ℝ) ≤ logLogN := by
        rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
        norm_num; exact hlogN_ge4
      linarith
    calc dist q y
        ≤ Real.sqrt 3 * dist (Φ q) (Φ y) := hq_le
      _ ≤ 2 * dist (Φ q) (Φ y) := mul_le_mul_of_nonneg_right hsq3_le dist_nonneg
      _ ≤ 2 * (13 * 10 ^ 6 * ε⁻¹ ^ 2 * logLogN * dist (Φ q) (Φ x)) :=
          mul_le_mul_of_nonneg_left hdist_l1 (by norm_num)
      _ ≤ 2 * (13 * 10 ^ 6 * ε⁻¹ ^ 2 * logLogN * dist q x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hhi (by positivity)) (by norm_num)
      _ = 26 * 10 ^ 6 * ε⁻¹ ^ 2 * logLogN * dist q x := by ring
  · -- Query time
    intro q
    simp only [Timed.bind_steps, Timed.tick_steps, Timed.tick_val]
    have hq1 := hquery1 (Φ q)
    have hlogM_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hm_pos)
    have hq1_bound : 10 ^ 9 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * logN ^ 2 ≤
        9 * 10 ^ 9 * 256 ^ 7 * (d : ℝ) ^ 28 * (logD + 1) * logN ^ 2 := by
      have hmul := mul_le_mul hm7 hlogM_le (by linarith) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 10 ^ 9)) (sq_nonneg logN)
      linarith
    have hmd : (m : ℝ) * (d : ℝ) + 1 + ((d : ℝ) + 1) ≤
        10 ^ 20 * (d : ℝ) ^ 28 * (logD + 1) * logN ^ 2 := by
      have hd5 : (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 28 := pow_le_pow_right₀ hd1 (by omega)
      have hd_28 : (d : ℝ) ≤ (d : ℝ) ^ 28 := by
        calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (d : ℝ) ^ 28 := pow_le_pow_right₀ hd1 (by omega)
      have hd28_1 : (1 : ℝ) ≤ (d : ℝ) ^ 28 := one_le_pow₀ hd1
      have h1 : (m : ℝ) * (d : ℝ) ≤ 256 * (d : ℝ) ^ 28 := by
        calc (m : ℝ) * (d : ℝ) ≤ (256 * (d : ℝ) ^ 4) * (d : ℝ) :=
              mul_le_mul_of_nonneg_right hm_le_r (by linarith)
          _ = 256 * (d : ℝ) ^ 5 := by ring
          _ ≤ 256 * (d : ℝ) ^ 28 := by linarith
      have hfac : (1 : ℝ) ≤ (logD + 1) * logN ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ 260 * (d : ℝ) ^ 28)
      have hpos : 0 ≤ (d : ℝ) ^ 28 * (logD + 1) * logN ^ 2 := by positivity
      linarith
    have hconst : (9 : ℝ) * 10 ^ 9 * 256 ^ 7 + 10 ^ 20 ≤ 10 ^ 28 := by norm_num
    have hpos : 0 ≤ (d : ℝ) ^ 28 * (logD + 1) * logN ^ 2 := by positivity
    push_cast
    change (m : ℝ) * (d : ℝ) + 1 +
      ((((l1DetANN Q hQ16 hε0).query (Φ q)).steps : ℝ) + ((d : ℝ) + 1)) ≤ _
    nlinarith
  · -- Space
    have hlogM_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hm_pos)
    have hs1_bound : 10 ^ 10 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * ε⁻¹ * (n : ℝ) ^ (1 + ε) *
          logN ^ 3 ≤
        9 * 10 ^ 10 * 256 ^ 7 * (d : ℝ) ^ 28 * (logD + 1) * ε⁻¹ * (n : ℝ) ^ (1 + ε) *
          logN ^ 3 := by
      have hmul := mul_le_mul hm7 hlogM_le (by linarith) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 10 ^ 10))
        (by positivity : 0 ≤ ε⁻¹ * (n : ℝ) ^ (1 + ε) * logN ^ 3)
      linarith
    have hnd : (n : ℝ) * (d : ℝ) ≤
        10 ^ 20 * (d : ℝ) ^ 28 * (logD + 1) * ε⁻¹ * (n : ℝ) ^ (1 + ε) * logN ^ 3 := by
      have hεinv : 1 < ε⁻¹ := one_lt_inv_iff₀.2 ⟨hε0, hε1⟩
      have hn_rpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hd_28 : (d : ℝ) ≤ (d : ℝ) ^ 28 := by
        calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (d : ℝ) ^ 28 := pow_le_pow_right₀ hd1 (by omega)
      have h1 : (n : ℝ) * (d : ℝ) ≤ (d : ℝ) ^ 28 * (n : ℝ) ^ (1 + ε) := by
        have := mul_le_mul hn_rpow hd_28 (by linarith) (by positivity)
        linarith
      have hfac : (1 : ℝ) ≤ (logD + 1) * ε⁻¹ * logN ^ 3 := by
        have ha : (1 : ℝ) ≤ (logD + 1) * ε⁻¹ := by nlinarith
        have hb : (1 : ℝ) ≤ logN ^ 3 := one_le_pow₀ (by linarith)
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤
        (d : ℝ) ^ 28 * (n : ℝ) ^ (1 + ε))
      have hpos : 0 ≤ (d : ℝ) ^ 28 * (logD + 1) * ε⁻¹ * (n : ℝ) ^ (1 + ε) * logN ^ 3 := by
        positivity
      nlinarith
    have hconst : (9 : ℝ) * 10 ^ 10 * 256 ^ 7 + 10 ^ 20 ≤ 10 ^ 29 := by norm_num
    have hpos : 0 ≤ (d : ℝ) ^ 28 * (logD + 1) * ε⁻¹ * (n : ℝ) ^ (1 + ε) * logN ^ 3 := by positivity
    push_cast
    nlinarith
  · -- Preprocessing time
    have hp1_bound : 10 ^ 12 * (m : ℝ) ^ 8 * (n : ℝ) ^ 11 ≤
        10 ^ 12 * 256 ^ 8 * (d : ℝ) ^ 32 * (n : ℝ) ^ 11 := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm8 (by norm_num : (0 : ℝ) ≤ 10 ^ 12))
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 11)
      linarith
    have hnmd : (n : ℝ) * (m : ℝ) * (d : ℝ) + 1 ≤ 10 ^ 20 * (d : ℝ) ^ 32 * (n : ℝ) ^ 11 := by
      have hn11 : (n : ℝ) ≤ (n : ℝ) ^ 11 := by
        calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ 11 := pow_le_pow_right₀ (by linarith) (by omega)
      have hd5 : (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 32 := pow_le_pow_right₀ hd1 (by omega)
      have h1 : (n : ℝ) * (m : ℝ) * (d : ℝ) ≤ 256 * (d : ℝ) ^ 32 * (n : ℝ) ^ 11 := by
        calc (n : ℝ) * (m : ℝ) * (d : ℝ)
            ≤ (n : ℝ) ^ 11 * (256 * (d : ℝ) ^ 4) * (d : ℝ) := by
              have ha := mul_le_mul hn11 hm_le_r (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right ha (by linarith)
          _ = 256 * (d : ℝ) ^ 5 * (n : ℝ) ^ 11 := by ring
          _ ≤ 256 * (d : ℝ) ^ 32 * (n : ℝ) ^ 11 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h11 : (1 : ℝ) ≤ (d : ℝ) ^ 32 * (n : ℝ) ^ 11 := by
        have hd32 : (1 : ℝ) ≤ (d : ℝ) ^ 32 := one_le_pow₀ hd1
        have hn11' : (1 : ℝ) ≤ (n : ℝ) ^ 11 := one_le_pow₀ (by linarith)
        nlinarith
      linarith
    have hconst : (10 : ℝ) ^ 12 * 256 ^ 8 + 10 ^ 20 ≤ 10 ^ 32 := by norm_num
    have hpos : 0 ≤ (d : ℝ) ^ 32 * (n : ℝ) ^ 11 := by positivity
    push_cast
    nlinarith

end Papers.arxiv_2608_22488
