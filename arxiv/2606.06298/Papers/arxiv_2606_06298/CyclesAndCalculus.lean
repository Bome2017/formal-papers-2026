module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Huang, Licheng Zhang, "On the
   maximum number of edges of k-cacti", arXiv:2606.06298, https://arxiv.org/abs/2606.06298.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06298.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sigma

/-!
# Edge-Cycle Enumeration in Complete Graphs and Threshold Asymptotics

This module proves the exact cycle count through a fixed edge of $K_r$, the elementary lower bound
on $\log(m!)$, and the explicit and asymptotic estimates on the excluded-minor threshold $R(k)$ from
Yuanqiu Huang and Licheng Zhang, *On the maximum number of edges of $k$-cacti*
(`arXiv:2606.06298v2`).

## Main declarations

- `Papers.arxiv_2606_06298.edgeCycleCount_completeGraph`: for $r \ge 3$ and distinct vertices
  $u \ne v$ in $K_r$, the number of simple cycles containing $uv$ equals
  $\lfloor e(r - 2)!\rfloor - 1$.
- `Papers.arxiv_2606_06298.isKCactus_completeGraph_iff`: for $r \ge 3$, $K_r$ is a $k$-cactus iff
  $\lfloor e(r - 2)!\rfloor - 1 \le k$.
- `Papers.arxiv_2606_06298.log_factorial_ge`: $\log(m!) \ge m(\log m - 1)$ for every integer
  $m \ge 1$.
- `Papers.arxiv_2606_06298.minorThreshold_le_ceil_three_log_div_log_log` and
  `Papers.arxiv_2606_06298.minorThreshold_isBigO`: explicit upper bound
  $R(k) \le \lceil 3 \log k / \log \log k \rceil + 2$ for $k \ge 16$ and the resulting asymptotic
  estimate $R(k) = O(\log k / \log \log k)$.
- `Papers.arxiv_2606_06298.floor_exp_mul_factorial_sub_one_le_of_floor_half` and
  `Papers.arxiv_2606_06298.exists_quarter_log_div_log_log_le_floor_half`: analytic lower-threshold
  estimates for $m = \lfloor \frac{1}{2} \log k / \log \log k \rfloor$.

## Source correspondence

Corresponds to Section 1.1 and the calculus steps of Proposition 4.2 in
`The_density_of_k-cacti_hz.tex` (`arXiv:2606.06298v2`):
- Lemma 1.5 (`The_density_of_k-cacti_hz.tex:338-343`): `edgeCycleCount_completeGraph`,
  `isKCactus_completeGraph_iff`.
- Observation 1.6 (`The_density_of_k-cacti_hz.tex:423-428`): `log_factorial_ge`.
- Lemma 1.7 (`The_density_of_k-cacti_hz.tex:440-450`):
  `minorThreshold_le_ceil_three_log_div_log_log`, `minorThreshold_isBigO`.
- Proposition 4.2 (`The_density_of_k-cacti_hz.tex:1171-1308`, analytic admissibility of
  $m = \lfloor \frac{1}{2} \log k / \log \log k \rfloor$):
  `floor_exp_mul_factorial_sub_one_le_of_floor_half`,
  `exists_quarter_log_div_log_log_le_floor_half`.

## Formalization Notes

None.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_06298

open SimpleGraph

/-! ### Taylor Series Floor Identity for $\lfloor e \, m! \rfloor$ -/

private lemma pow_mul_factorial_le {m : ℕ} (k : ℕ) :
    (m + 1) ^ (k + 1) * m.factorial ≤ (k + (m + 1)).factorial := by
  induction k with
  | zero =>
    simp [Nat.factorial_succ, mul_comm]
  | succ k ih =>
    calc
      (m + 1) ^ (k + 2) * m.factorial
          = (m + 1) * ((m + 1) ^ (k + 1) * m.factorial) := by ring
      _ ≤ (m + 1) * (k + (m + 1)).factorial := Nat.mul_le_mul_left (m + 1) ih
      _ ≤ (k + 1 + (m + 1)) * (k + (m + 1)).factorial :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (k + 1 + (m + 1)).factorial := by
          rw [show k + 1 + (m + 1) = (k + (m + 1)) + 1 by omega, Nat.factorial_succ]

private lemma floor_exp_one_mul_factorial {m : ℕ} (hm : 1 ≤ m) :
    ⌊Real.exp 1 * (m.factorial : ℝ)⌋ =
      ((∑ i ∈ Finset.range (m + 1), m.factorial / i.factorial : ℕ) : ℤ) := by
  let S : ℕ := ∑ i ∈ Finset.range (m + 1), m.factorial / i.factorial
  have hS_real : (S : ℝ) = ∑ i ∈ Finset.range (m + 1), (m.factorial : ℝ) / (i.factorial : ℝ) := by
    simp only [S, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Finset.mem_range_succ_iff.mp hi
    have hmul : (m.factorial / i.factorial) * i.factorial = m.factorial :=
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi_le)
    rw [eq_div_iff (by positivity : (i.factorial : ℝ) ≠ 0)]
    exact_mod_cast hmul
  have hsum1 : Summable (fun i : ℕ ↦ (1 : ℝ) ^ i / (i.factorial : ℝ)) :=
    Real.summable_pow_div_factorial 1
  have hexp1 : Real.exp 1 = ∑' i : ℕ, (1 : ℝ) / (i.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun i ↦ by simp
  have hf_sum : Summable (fun i : ℕ ↦ (m.factorial : ℝ) / (i.factorial : ℝ)) := by
    have h := hsum1.mul_left (m.factorial : ℝ)
    refine h.congr fun i ↦ ?_
    simp [div_eq_mul_inv]
  have hexp_mul : Real.exp 1 * (m.factorial : ℝ) =
      ∑' i : ℕ, (m.factorial : ℝ) / (i.factorial : ℝ) := by
    rw [hexp1, ← tsum_mul_right]
    exact tsum_congr fun i ↦ by ring
  have hsplit : (∑' i : ℕ, (m.factorial : ℝ) / (i.factorial : ℝ)) =
      (∑ i ∈ Finset.range (m + 1), (m.factorial : ℝ) / (i.factorial : ℝ)) +
        ∑' k : ℕ, (m.factorial : ℝ) / ((k + (m + 1)).factorial : ℝ) :=
    (hf_sum.sum_add_tsum_nat_add (m + 1)).symm
  let tail : ℕ → ℝ := fun k ↦ (m.factorial : ℝ) / ((k + (m + 1)).factorial : ℝ)
  have htail_sum : Summable tail :=
    (summable_nat_add_iff (m + 1)).mpr hf_sum
  have htail_nonneg : 0 ≤ ∑' k : ℕ, tail k :=
    tsum_nonneg fun k ↦ by dsimp [tail]; positivity
  let geom : ℕ → ℝ := fun k ↦ ((1 : ℝ) / (m + 1 : ℝ)) ^ (k + 1)
  have hr_nonneg : 0 ≤ (1 : ℝ) / (m + 1 : ℝ) := by positivity
  have hr_lt_one : (1 : ℝ) / (m + 1 : ℝ) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hgeom_base : Summable (fun k : ℕ ↦ ((1 : ℝ) / (m + 1 : ℝ)) ^ k) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt_one
  have hgeom_sum : Summable geom := by
    have h := hgeom_base.mul_left ((1 : ℝ) / (m + 1 : ℝ))
    refine h.congr fun k ↦ ?_
    dsimp [geom]
    ring
  have htail_le_geom : ∀ k : ℕ, tail k ≤ geom k := by
    intro k
    dsimp [tail, geom]
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hreal : (((m + 1) ^ (k + 1) * m.factorial : ℕ) : ℝ) ≤
        ((k + (m + 1)).factorial : ℝ) := by
      exact_mod_cast pow_mul_factorial_le k
    push_cast at hreal
    linarith
  have htail_lt_at_one : tail 1 < geom 1 := by
    dsimp [tail, geom]
    rw [one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hstrict : (m + 1) ^ 2 * m.factorial < (1 + (m + 1)).factorial := by
      have h1 : (m + 1) ^ 2 * m.factorial = (m + 1) * (m + 1).factorial := by
        rw [Nat.factorial_succ]; ring
      have h2 : (1 + (m + 1)).factorial = (m + 2) * (m + 1).factorial := by
        rw [show 1 + (m + 1) = (m + 1) + 1 by omega, Nat.factorial_succ]
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
    have hreal : (((m + 1) ^ 2 * m.factorial : ℕ) : ℝ) < ((1 + (m + 1)).factorial : ℝ) := by
      exact_mod_cast hstrict
    push_cast at hreal
    linarith
  have htsum_lt : (∑' k : ℕ, tail k) < ∑' k : ℕ, geom k :=
    htail_sum.tsum_lt_tsum htail_le_geom htail_lt_at_one hgeom_sum
  have hgeom_val : (∑' k : ℕ, geom k) = 1 / (m : ℝ) := by
    have hfactor : (∑' k : ℕ, geom k) =
        ((1 : ℝ) / (m + 1 : ℝ)) * ∑' k : ℕ, ((1 : ℝ) / (m + 1 : ℝ)) ^ k := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by dsimp [geom]; ring
    rw [hfactor, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp [hm_pos.ne', hm1_pos.ne']
    ring
  have hinv_le_one : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hm)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have htail_lt_one : (∑' k : ℕ, tail k) < 1 := htsum_lt.trans_le (hgeom_val ▸ hinv_le_one)
  rw [Int.floor_eq_iff, Int.cast_natCast, hexp_mul, hsplit, ← hS_real]
  exact ⟨by linarith, by linarith⟩

/-! ### Cycle Enumeration Through an Edge of $K_r$ -/

private lemma edges_mapLe {W : Type*} {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂) {a b : W}
    (p : H₁.Walk a b) : (p.mapLe hle).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma closed_isPath_eq_nil {W : Type*} {H : SimpleGraph W} {a b : W}
    (p : H.Walk a b) (hp : p.IsPath) (hab : a = b) : p = hab ▸ Walk.nil := by
  cases p with
  | nil =>
    cases hab
    rfl
  | @cons _ w _ hadj q =>
    subst hab
    have hnot : a ∉ q.support := (Walk.cons_isPath_iff hadj q).mp hp |>.2
    exact absurd q.end_mem_support hnot

private lemma eq_of_isPath_of_mem_edges_iff {W : Type*} {H : SimpleGraph W} {a b : W}
    {p₁ p₂ : H.Walk a b} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (he : ∀ e, e ∈ p₁.edges ↔ e ∈ p₂.edges) : p₁ = p₂ := by
  induction p₁ with
  | @nil u =>
    exact (closed_isPath_eq_nil p₂ hp₂ rfl).symm
  | @cons u w₁ b hadj₁ q₁ ih =>
    have hq₁ : q₁.IsPath := (Walk.cons_isPath_iff hadj₁ q₁).mp hp₁ |>.1
    have hu₁ : u ∉ q₁.support := (Walk.cons_isPath_iff hadj₁ q₁).mp hp₁ |>.2
    cases p₂ with
    | nil =>
      exfalso
      have hmem : s(u, w₁) ∈ (Walk.nil : H.Walk u u).edges :=
        (he s(u, w₁)).mp (by simp)
      simp at hmem
    | @cons _ w₂ _ hadj₂ q₂ =>
      have hq₂ : q₂.IsPath := (Walk.cons_isPath_iff hadj₂ q₂).mp hp₂ |>.1
      have hu₂ : u ∉ q₂.support := (Walk.cons_isPath_iff hadj₂ q₂).mp hp₂ |>.2
      have hmem₂ : s(u, w₁) ∈ (Walk.cons hadj₂ q₂).edges :=
        (he s(u, w₁)).mp (by simp)
      simp only [Walk.edges_cons, List.mem_cons] at hmem₂
      have hw_eq : w₁ = w₂ := by
        rcases hmem₂ with heq | hq₂_mem
        · rcases Sym2.eq_iff.mp heq with ⟨-, hw⟩ | ⟨huw, -⟩
          · exact hw
          · exact absurd huw (H.ne_of_adj hadj₂)
        · exact absurd (q₂.fst_mem_support_of_mem_edges hq₂_mem) hu₂
      subst hw_eq
      congr 1
      apply ih hq₁ hq₂
      intro e
      have hnot₁ : e ∈ q₁.edges → e ≠ s(u, w₁) := by
        intro hmem heq
        subst heq
        exact hu₁ (q₁.fst_mem_support_of_mem_edges hmem)
      have hnot₂ : e ∈ q₂.edges → e ≠ s(u, w₁) := by
        intro hmem heq
        subst heq
        exact hu₂ (q₂.fst_mem_support_of_mem_edges hmem)
      have he' := he e
      simp only [Walk.edges_cons, List.mem_cons] at he'
      exact ⟨fun h ↦ (he'.mp (Or.inr h)).resolve_left (hnot₁ h),
             fun h ↦ (he'.mpr (Or.inr h)).resolve_left (hnot₂ h)⟩

private lemma walk_ext_support {W : Type*} {H : SimpleGraph W} {a b : W}
    {p₁ p₂ : H.Walk a b} (h : p₁.support = p₂.support) : p₁ = p₂ := by
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | @cons u w₁ b hadj₁ q₁ ih =>
    cases p₂ with
    | nil => simp at h
    | @cons _ w₂ _ hadj₂ q₂ =>
      simp only [Walk.support_cons, List.cons.injEq] at h
      have hw : w₁ = w₂ := by
        cases q₁ <;> cases q₂ <;> simp_all
      subst hw
      exact congrArg (Walk.cons hadj₁) (ih h.2)

private lemma exists_cons_of_walk_ne {W : Type*} {H : SimpleGraph W} {a b : W}
    (p : H.Walk a b) (hne : ¬p.Nil) :
    ∃ (x : W) (hadj : H.Adj a x) (q : H.Walk x b), p = Walk.cons hadj q := by
  cases p with
  | nil => exact absurd Walk.Nil.nil hne
  | cons hadj q => exact ⟨_, hadj, q, rfl⟩

private noncomputable def cycleThroughEdgeEquivPath {r : ℕ} {u v : Fin r} (huv : u ≠ v) :
    {γ : SimpleCycle (⊤ : SimpleGraph (Fin r)) // s(u, v) ∈ γ.edges} ≃
      {p : ((⊤ : SimpleGraph (Fin r)).deleteEdges {s(u, v)}).Walk u v // p.IsPath} := by
  let G : SimpleGraph (Fin r) := ⊤
  let G' : SimpleGraph (Fin r) := G.deleteEdges {s(u, v)}
  have hvu_G : G.Adj v u := huv.symm
  let toCycle : {p : G'.Walk u v // p.IsPath} → {γ : SimpleCycle G // s(u, v) ∈ γ.edges} :=
    fun ⟨p, hp⟩ ↦
      let p₀ : G.Walk u v := p.mapLe (deleteEdges_le _)
      have hp₀ : p₀.IsPath := hp.mapLe _
      have hnot : s(v, u) ∉ p₀.edges := by
        rw [edges_mapLe]
        intro hmem
        have hedge := p.edges_subset_edgeSet hmem
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hedge
        exact hedge.2 Sym2.eq_swap
      have hc : (Walk.cons hvu_G p₀).IsCycle :=
        (Walk.cons_isCycle_iff p₀ hvu_G).mpr ⟨hp₀, hnot⟩
      ⟨SimpleCycle.ofWalk (Walk.cons hvu_G p₀) hc, by
        rw [SimpleCycle.mem_edges_ofWalk_iff]
        simp [Sym2.eq_swap]⟩
  have hinj : Function.Injective toCycle := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    have hedges_eq : ∀ e, e ∈ (toCycle ⟨p₁, hp₁⟩).1.edges ↔ e ∈ (toCycle ⟨p₂, hp₂⟩).1.edges :=
      fun e ↦ by rw [congrArg Subtype.val heq]
    have hnot₁ : s(v, u) ∉ p₁.edges := by
      intro hmem
      have hedge := p₁.edges_subset_edgeSet hmem
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hedge
      exact hedge.2 Sym2.eq_swap
    have hnot₂ : s(v, u) ∉ p₂.edges := by
      intro hmem
      have hedge := p₂.edges_subset_edgeSet hmem
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hedge
      exact hedge.2 Sym2.eq_swap
    apply Subtype.ext
    apply eq_of_isPath_of_mem_edges_iff hp₁ hp₂
    intro e
    have he := hedges_eq e
    simp only [toCycle, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, edges_mapLe,
      List.mem_cons] at he
    constructor
    · intro h₁
      have hne_vu : e ≠ s(v, u) := fun h ↦ hnot₁ (h ▸ h₁)
      exact (he.mp (Or.inr h₁)).resolve_left hne_vu
    · intro h₂
      have hne_vu : e ≠ s(v, u) := fun h ↦ hnot₂ (h ▸ h₂)
      exact (he.mpr (Or.inr h₂)).resolve_left hne_vu
  have hsurj : Function.Surjective toCycle := by
    rintro ⟨γ, hγ⟩
    classical
    obtain ⟨w, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    have he₀ : s(u, v) ∈ c₀.edges := (SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ _).mp hγ
    have hv₀ : v ∈ c₀.support := c₀.snd_mem_support_of_mem_edges he₀
    let c₁ : G.Walk v v := c₀.rotate v hv₀
    have hc₁ : c₁.IsCycle := hc₀.rotate hv₀
    have hγ_eq : SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₀ hc₀ :=
      SimpleCycle.ofWalk_rotate c₀ hc₀ hv₀
    have he₁ : s(v, u) ∈ c₁.edges := by
      have h1 : s(u, v) ∈ (SimpleCycle.ofWalk c₁ hc₁).edges := hγ_eq.symm ▸ hγ
      rw [SimpleCycle.mem_edges_ofWalk_iff, Sym2.eq_swap] at h1
      exact h1
    obtain ⟨x, hvx, rest, hc₁_eq⟩ := exists_cons_of_walk_ne c₁ hc₁.not_nil
    have hrest_cycle : (Walk.cons hvx rest).IsCycle := hc₁_eq ▸ hc₁
    have hrest_path : rest.IsPath := (Walk.cons_isCycle_iff rest hvx).mp hrest_cycle |>.1
    have hnot_vx : s(v, x) ∉ rest.edges := (Walk.cons_isCycle_iff rest hvx).mp hrest_cycle |>.2
    by_cases hxu : x = u
    · subst x
      have hG'_edges : ∀ e ∈ rest.edges, e ∈ G'.edgeSet := by
        intro e he
        rw [show G'.edgeSet = G.edgeSet \ {s(u, v)} from edgeSet_deleteEdges _]
        refine Set.mem_sdiff_singleton.mpr ⟨rest.edges_subset_edgeSet he, ?_⟩
        intro heq
        rw [heq, Sym2.eq_swap] at he
        exact hnot_vx he
      let p : G'.Walk u v := rest.transfer G' hG'_edges
      have hp : p.IsPath := hrest_path.transfer _
      refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
      change (toCycle ⟨p, hp⟩).1 = SimpleCycle.ofWalk c₀ hc₀
      rw [← hγ_eq]
      apply SimpleCycle.ext
      ext e
      simp only [toCycle, p, SimpleCycle.mem_edges_ofWalk_iff, hc₁_eq, Walk.edges_cons,
        edges_mapLe, Walk.edges_transfer _ hG'_edges]
    · have he_rest : s(v, u) ∈ rest.edges := by
        rw [hc₁_eq, Walk.edges_cons, List.mem_cons] at he₁
        refine he₁.resolve_left ?_
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨-, hux⟩ | ⟨hvx', -⟩
        · exact hxu hux.symm
        · exact (G.ne_of_adj hvx) hvx'
      obtain ⟨y, hvy, q, hrev_eq⟩ := exists_cons_of_walk_ne rest.reverse
        (Walk.not_nil_of_ne (G.ne_of_adj hvx))
      have hrev_path : (Walk.cons hvy q).IsPath := hrev_eq ▸ hrest_path.reverse
      have hq_path : q.IsPath := (Walk.cons_isPath_iff hvy q).mp hrev_path |>.1
      have hv_not_q : v ∉ q.support := (Walk.cons_isPath_iff hvy q).mp hrev_path |>.2
      have he_rev : s(v, u) ∈ (Walk.cons hvy q).edges := by
        rw [← hrev_eq, Walk.edges_reverse, List.mem_reverse]
        exact he_rest
      simp only [Walk.edges_cons, List.mem_cons] at he_rev
      have hyu : y = u := by
        rcases he_rev with heq | hq_mem
        · rcases Sym2.eq_iff.mp heq with ⟨-, huy⟩ | ⟨hvy', -⟩
          · exact huy.symm
          · exact absurd hvy' (G.ne_of_adj hvy)
        · exact absurd (q.fst_mem_support_of_mem_edges hq_mem) hv_not_q
      subst y
      let rest' : G.Walk u v := q.concat hvx.symm
      have hrest'_path : rest'.IsPath := hq_path.concat hv_not_q hvx.symm
      have hnot_vu' : s(v, u) ∉ rest'.edges := by
        rw [show rest'.edges = q.edges ++ [s(x, v)] from
              (Walk.edges_concat q hvx.symm).trans List.concat_eq_append,
            List.mem_append, List.mem_singleton]
        rintro (hq_mem | heq)
        · exact hv_not_q (q.fst_mem_support_of_mem_edges hq_mem)
        · rcases Sym2.eq_iff.mp heq with ⟨hvx', -⟩ | ⟨-, hux⟩
          · exact (G.ne_of_adj hvx) hvx'
          · exact hxu hux.symm
      have hG'_edges : ∀ e ∈ rest'.edges, e ∈ G'.edgeSet := by
        intro e he
        rw [show G'.edgeSet = G.edgeSet \ {s(u, v)} from edgeSet_deleteEdges _]
        refine Set.mem_sdiff_singleton.mpr ⟨rest'.edges_subset_edgeSet he, ?_⟩
        intro heq
        rw [heq, Sym2.eq_swap] at he
        exact hnot_vu' he
      let p : G'.Walk u v := rest'.transfer G' hG'_edges
      have hp : p.IsPath := hrest'_path.transfer _
      refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
      change (toCycle ⟨p, hp⟩).1 = SimpleCycle.ofWalk c₀ hc₀
      rw [← hγ_eq]
      apply SimpleCycle.ext
      ext e
      simp only [toCycle, p, rest', SimpleCycle.mem_edges_ofWalk_iff, hc₁_eq, Walk.edges_cons,
        edges_mapLe, Walk.edges_transfer _ hG'_edges, Walk.edges_concat, List.concat_eq_append,
        List.mem_cons, List.mem_append]
      have hrest_edges : ∀ f, f ∈ rest.edges ↔ f = s(v, u) ∨ f ∈ q.edges := by
        intro f
        rw [← List.mem_reverse, ← Walk.edges_reverse, hrev_eq, Walk.edges_cons, List.mem_cons]
      rw [hrest_edges e]
      have hswap : s(x, v) = s(v, x) := Sym2.eq_swap
      rw [hswap]
      tauto
  exact (Equiv.ofBijective toCycle ⟨hinj, hsurj⟩).symm

private def chainFromInternal {r : ℕ} {u v : Fin r}
    (w : {x : Fin r // x ≠ u ∧ x ≠ v}) :
    ∀ (ws : List {x : Fin r // x ≠ u ∧ x ≠ v}), (w :: ws).Nodup →
      ((⊤ : SimpleGraph (Fin r)).deleteEdges {s(u, v)}).Walk w.1 v
  | [], _ =>
    Walk.cons
      (by
        rw [deleteEdges_adj, top_adj]
        refine ⟨w.2.2, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨hwu, -⟩ | ⟨hwv, -⟩)
        · exact w.2.1 hwu
        · exact w.2.2 hwv)
      Walk.nil
  | y :: ys, hnd =>
    Walk.cons
      (by
        have hwy : w ≠ y := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
        have hwy_val : w.1 ≠ y.1 := fun h ↦ hwy (Subtype.ext h)
        rw [deleteEdges_adj, top_adj]
        refine ⟨hwy_val, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨hwu, -⟩ | ⟨hwv, -⟩)
        · exact w.2.1 hwu
        · exact w.2.2 hwv)
      (chainFromInternal y ys hnd.of_cons)

private lemma support_chainFromInternal {r : ℕ} {u v : Fin r}
    (w : {x : Fin r // x ≠ u ∧ x ≠ v}) (ws : List {x : Fin r // x ≠ u ∧ x ≠ v})
    (hnd : (w :: ws).Nodup) :
    (chainFromInternal w ws hnd).support = w.1 :: (ws.map Subtype.val ++ [v]) := by
  induction ws generalizing w with
  | nil => rfl
  | cons y ys ih =>
    simp only [chainFromInternal, Walk.support_cons, ih y hnd.of_cons, List.map_cons,
      List.cons_append]

private noncomputable def pathEquivInternalList {r : ℕ} {u v : Fin r} (huv : u ≠ v) :
    {p : ((⊤ : SimpleGraph (Fin r)).deleteEdges {s(u, v)}).Walk u v // p.IsPath} ≃
      {l : List {x : Fin r // x ≠ u ∧ x ≠ v} // l.Nodup ∧ l ≠ []} := by
  let U := {x : Fin r // x ≠ u ∧ x ≠ v}
  let G' : SimpleGraph (Fin r) := (⊤ : SimpleGraph (Fin r)).deleteEdges {s(u, v)}
  let toPath : {l : List U // l.Nodup ∧ l ≠ []} → {p : G'.Walk u v // p.IsPath} :=
    fun ⟨l, hnd, hne⟩ ↦
      match l, hnd, hne with
      | w₀ :: ws, hnd, _ =>
        have huw₀ : G'.Adj u w₀.1 := by
          rw [deleteEdges_adj, top_adj]
          refine ⟨w₀.2.1.symm, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨-, hwv⟩ | ⟨huv', -⟩)
          · exact w₀.2.2 hwv
          · exact huv huv'
        let p : G'.Walk u v := Walk.cons huw₀ (chainFromInternal w₀ ws hnd)
        have hsup : p.support = u :: ((w₀ :: ws).map Subtype.val ++ [v]) := by
          simp [p, support_chainFromInternal]
        have hp : p.IsPath := by
          rw [Walk.isPath_def, hsup, List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
            refine ⟨?_, huv⟩
            rintro ⟨z, -, hzu⟩
            exact z.2.1 hzu
          · rw [List.nodup_append]
            refine ⟨hnd.map Subtype.val_injective, List.nodup_singleton v, ?_⟩
            intro a ha b hb hab
            rw [List.mem_singleton] at hb
            subst hb
            rw [List.mem_map] at ha
            obtain ⟨z, -, hza⟩ := ha
            exact z.2.2 (hab ▸ hza)
        ⟨p, hp⟩
  have hsup_toPath : ∀ x : {l : List U // l.Nodup ∧ l ≠ []},
      (toPath x).1.support = u :: (x.1.map Subtype.val ++ [v]) := by
    rintro ⟨l, hnd, hne⟩
    match l, hnd, hne with
    | w₀ :: ws, hnd, _ =>
      simp [toPath, support_chainFromInternal]
  have hinj : Function.Injective toPath := by
    intro x₁ x₂ heq
    have hsup := congrArg (fun q : {p : G'.Walk u v // p.IsPath} ↦ q.1.support) heq
    rw [hsup_toPath x₁, hsup_toPath x₂, List.cons.injEq, List.append_left_inj] at hsup
    exact Subtype.ext (List.map_injective_iff.mpr Subtype.val_injective hsup.2)
  have hsurj : Function.Surjective toPath := by
    rintro ⟨p, hp⟩
    obtain ⟨w₁, hadj₁, q, rfl⟩ := exists_cons_of_walk_ne p (Walk.not_nil_of_ne huv)
    have hq_ne_nil : ¬q.Nil := by
      intro hnil
      cases hnil
      rw [deleteEdges_adj] at hadj₁
      exact hadj₁.2 (Set.mem_singleton _)
    have hq_last : q.support.getLast (by simp) = v := Walk.getLast_support q
    have hq_split : q.support = q.support.dropLast ++ [v] := by
      conv_lhs => rw [← List.dropLast_append_getLast (l := q.support) (by simp), hq_last]
    let raw : List (Fin r) := q.support.dropLast
    have hraw_ne : raw ≠ [] := by
      obtain ⟨w₂, hadj₂, q', rfl⟩ := exists_cons_of_walk_ne q hq_ne_nil
      change (w₁ :: q'.support).dropLast ≠ []
      cases hsup' : q'.support with
      | nil => exact absurd hsup' (Walk.support_ne_nil q')
      | cons _ _ => simp
    have hp_sup : (Walk.cons hadj₁ q).support = u :: (raw ++ [v]) := by
      rw [Walk.support_cons, hq_split]
    have hnd_all : (u :: (raw ++ [v])).Nodup := hp_sup ▸ hp.support_nodup
    have hu_not : u ∉ raw ++ [v] := (List.nodup_cons.mp hnd_all).1
    have hnd_app : (raw ++ [v]).Nodup := (List.nodup_cons.mp hnd_all).2
    have hraw_nd : raw.Nodup := (List.nodup_append.mp hnd_app).1
    have hmem_U : ∀ x ∈ raw, x ≠ u ∧ x ≠ v := by
      intro x hx
      refine ⟨fun hxu ↦ hu_not (List.mem_append_left _ (hxu ▸ hx)), ?_⟩
      intro hxv
      exact (List.nodup_append.mp hnd_app).2.2 x hx v (List.mem_singleton_self v) hxv
    let l : List U := raw.pmap Subtype.mk hmem_U
    have hl_map : l.map Subtype.val = raw := by
      have haux : ∀ (xs : List (Fin r)) (h : ∀ x ∈ xs, x ≠ u ∧ x ≠ v),
          (xs.pmap Subtype.mk h).map Subtype.val = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons a as ih =>
          intro h
          exact congrArg (a :: ·) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))
      exact haux raw hmem_U
    have hl_nd : l.Nodup := by
      rw [← hl_map] at hraw_nd
      exact List.Nodup.of_map _ hraw_nd
    have hl_ne : l ≠ [] := by
      intro hnil
      apply hraw_ne
      rw [← hl_map, hnil]
      rfl
    refine ⟨⟨l, hl_nd, hl_ne⟩, Subtype.ext ?_⟩
    apply walk_ext_support
    change (toPath ⟨l, hl_nd, hl_ne⟩).1.support = (Walk.cons hadj₁ q).support
    rw [hsup_toPath ⟨l, hl_nd, hl_ne⟩, hl_map, hp_sup]
  exact (Equiv.ofBijective toPath ⟨hinj, hsurj⟩).symm

private noncomputable def internalListEquivSigmaEmbedding {r : ℕ} (u v : Fin r) (huv : u ≠ v) :
    {l : List {x : Fin r // x ≠ u ∧ x ≠ v} // l.Nodup ∧ l ≠ []} ≃
      Σ j : Finset.Icc 1 (r - 2), (Fin j.1 ↪ {x : Fin r // x ≠ u ∧ x ≠ v}) := by
  let U := {x : Fin r // x ≠ u ∧ x ≠ v}
  have hcardU : Fintype.card U = r - 2 := by
    classical
    have heq : Fintype.card U = ((Finset.univ.erase u).erase v).card := by
      rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v)]
      intro x
      simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    omega
  let fromEmb : (Σ j : Finset.Icc 1 (r - 2), (Fin j.1 ↪ U)) →
      {l : List U // l.Nodup ∧ l ≠ []} :=
    fun ⟨j, f⟩ ↦
      ⟨List.ofFn f, List.nodup_ofFn.mpr f.injective, by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_ofFn, List.length_nil] at hlen
        have hj1 := (Finset.mem_Icc.mp j.2).1
        omega⟩
  have hinj : Function.Injective fromEmb := by
    rintro ⟨⟨m₁, hm₁⟩, f₁⟩ ⟨⟨m₂, hm₂⟩, f₂⟩ heq
    have hlist : List.ofFn f₁ = List.ofFn f₂ := congrArg Subtype.val heq
    have hm_eq : m₁ = m₂ := by
      have hlen := congrArg List.length hlist
      simpa only [List.length_ofFn] using hlen
    subst hm_eq
    congr 1
    ext i : 1
    have hget := congrArg (fun l : List U ↦ l[i.1]?) hlist
    simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  have hsurj : Function.Surjective fromEmb := by
    rintro ⟨l, hnd, hne⟩
    have hpos : 1 ≤ l.length := by
      cases l with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have hle : l.length ≤ r - 2 := hcardU ▸ hnd.length_le_card
    let j : Finset.Icc 1 (r - 2) := ⟨l.length, Finset.mem_Icc.mpr ⟨hpos, hle⟩⟩
    let f : Fin l.length ↪ U :=
      ⟨fun i ↦ l[i.1]'i.2, fun i₁ i₂ h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)⟩
    refine ⟨⟨j, f⟩, Subtype.ext ?_⟩
    exact List.ofFn_getElem
  exact (Equiv.ofBijective fromEmb ⟨hinj, hsurj⟩).symm

/-- In the complete graph $K_r$ ($r \ge 3$), every edge $uv$ lies on exactly
$\lfloor e(r - 2)!\rfloor - 1$ unoriented simple cycles. -/
theorem edgeCycleCount_completeGraph {r : ℕ} (hr : 3 ≤ r) {u v : Fin r} (huv : u ≠ v) :
    (edgeCycleCount (⊤ : SimpleGraph (Fin r)) s(u, v) : ℤ) =
      ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1 := by
  classical
  let G : SimpleGraph (Fin r) := ⊤
  let U := {x : Fin r // x ≠ u ∧ x ≠ v}
  have hcardU : Fintype.card U = r - 2 := by
    have heq : Fintype.card U = ((Finset.univ.erase u).erase v).card := by
      rw [Fintype.card_of_subtype ((Finset.univ.erase u).erase v)]
      intro x
      simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    omega
  let filt : Finset (SimpleCycle G) := G.allSimpleCycles.filter fun γ ↦ s(u, v) ∈ γ.edges
  let filtEquiv : filt ≃ {γ : SimpleCycle G // s(u, v) ∈ γ.edges} :=
    { toFun := fun ⟨γ, h⟩ ↦ ⟨γ, (Finset.mem_filter.mp h).2⟩
      invFun := fun ⟨γ, h⟩ ↦ ⟨γ, Finset.mem_filter.mpr ⟨G.mem_allSimpleCycles γ, h⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_cyc : edgeCycleCount G s(u, v) = Fintype.card filt := by
    rw [SimpleGraph.edgeCycleCount_def, ← Fintype.card_coe]
  let eqv :=
    filtEquiv.trans ((cycleThroughEdgeEquivPath huv).trans
      ((pathEquivInternalList huv).trans (internalListEquivSigmaEmbedding u v huv)))
  rw [hcard_cyc, Fintype.card_congr eqv, Fintype.card_sigma]
  have hsum_emb : (∑ j : Finset.Icc 1 (r - 2), Fintype.card (Fin j.1 ↪ U)) =
      ∑ j ∈ Finset.Icc 1 (r - 2), (r - 2).factorial / (r - 2 - j).factorial := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.Icc 1 (r - 2))
      (fun j ↦ (r - 2).factorial / (r - 2 - j).factorial)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_embedding_eq, Fintype.card_fin, hcardU,
        Nat.descFactorial_eq_div (Finset.mem_Icc.mp j.2).2]
  rw [hsum_emb]
  let m : ℕ := r - 2
  have hm : 1 ≤ m := by omega
  have hreindex : (∑ j ∈ Finset.Icc 1 m, m.factorial / (m - j).factorial) =
      ∑ i ∈ Finset.range m, m.factorial / i.factorial := by
    refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_Icc.mp hj₁
      have h2 := Finset.mem_Icc.mp hj₂
      omega
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact ⟨m - i, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j _
      rfl
  change ((∑ j ∈ Finset.Icc 1 m, m.factorial / (m - j).factorial : ℕ) : ℤ) =
    ⌊Real.exp 1 * (m.factorial : ℝ)⌋ - 1
  rw [hreindex, floor_exp_one_mul_factorial hm, Finset.sum_range_succ,
      Nat.div_self (Nat.factorial_pos m)]
  omega

/-- For $r \ge 3$, the complete graph $K_r$ is a $k$-cactus if and only if
$\lfloor e(r - 2)!\rfloor - 1 \le k$. -/
theorem isKCactus_completeGraph_iff {r k : ℕ} (hr : 3 ≤ r) :
    IsKCactus (⊤ : SimpleGraph (Fin r)) k ↔
      ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1 ≤ (k : ℤ) := by
  rw [isKCactus_iff]
  constructor
  · intro hk
    let u : Fin r := ⟨0, by omega⟩
    let v : Fin r := ⟨1, by omega⟩
    have huv : u ≠ v := fun h ↦ by simpa [u, v] using congrArg Fin.val h
    have he : s(u, v) ∈ (⊤ : SimpleGraph (Fin r)).edgeSet := by
      rw [mem_edgeSet, top_adj]
      exact huv
    have hle : (edgeCycleCount (⊤ : SimpleGraph (Fin r)) s(u, v) : ℤ) ≤ (k : ℤ) := by
      exact_mod_cast hk s(u, v) he
    rwa [edgeCycleCount_completeGraph hr huv] at hle
  · intro hk e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph (Fin r)).ne_of_adj
        ((⊤ : SimpleGraph (Fin r)).mem_edgeSet.mp he)
      have hle : (edgeCycleCount (⊤ : SimpleGraph (Fin r)) s(u, v) : ℤ) ≤ (k : ℤ) := by
        rw [edgeCycleCount_completeGraph hr huv]
        exact hk
      exact_mod_cast hle

/-! ### Factorial Lower Bound and Threshold Asymptotics -/

/-- For every integer $m \ge 1$, $\log(m!) \ge m(\log m - 1)$. -/
theorem log_factorial_ge {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (Real.log m - 1) ≤ Real.log (m.factorial) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm_le_sum : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1), (m : ℝ) ^ j / (j.factorial : ℝ) :=
    Finset.single_le_sum (f := fun j : ℕ ↦ (m : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hsum_le_exp : (∑ j ∈ Finset.range (m + 1), (m : ℝ) ^ j / (j.factorial : ℝ)) ≤
      Real.exp m :=
    Real.sum_le_exp_of_nonneg hm_pos.le (m + 1)
  have hpow_le : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m :=
    hterm_le_sum.trans hsum_le_exp
  have hdiv_le_fac : (m : ℝ) ^ m / Real.exp m ≤ (m.factorial : ℝ) := by
    rw [div_le_iff₀ (Real.exp_pos m)]
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp hpow_le
    linarith
  have hlog := Real.log_le_log (by positivity) hdiv_le_fac
  rw [Real.log_div (by positivity) (Real.exp_pos m).ne', Real.log_pow, Real.log_exp] at hlog
  linarith

private lemma minorThreshold_le_ceil_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    minorThreshold k ≤ Nat.ceil (3 * Real.log k / Real.log (Real.log k)) + 2 := by
  let L : ℝ := Real.log k
  let LL : ℝ := Real.log L
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp_lt_three : Real.exp 1 < 3 := by
    have h := Real.exp_one_lt_d9
    linarith
  have h1_lt_log3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt_three
  have hlog3_le_L : Real.log 3 ≤ L := Real.log_le_log (by positivity) hk_real
  have h1_lt_L : 1 < L := h1_lt_log3.trans_le hlog3_le_L
  have hLL_pos : 0 < LL := Real.log_pos h1_lt_L
  have hLL_lt_L : LL < L := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < L)
    linarith
  have h1_lt_quot : 1 < L / LL := (one_lt_div hLL_pos).mpr hLL_lt_L
  let m : ℕ := Nat.ceil (3 * L / LL)
  have hquot_le_m : 3 * L / LL ≤ (m : ℝ) := Nat.le_ceil _
  have hquot_eq' : 3 * (L / LL) = 3 * L / LL := by ring
  have h3_lt_m_real : (3 : ℝ) < (m : ℝ) := by linarith
  have hm_ge_4 : 4 ≤ m := by
    have : 3 < m := by exact_mod_cast h3_lt_m_real
    omega
  have hm_ge_1 : 1 ≤ m := by omega
  have hlog_m_ge : Real.log 3 + LL - Real.log LL ≤ Real.log m := by
    have hpos_q : 0 < 3 * L / LL := by positivity
    have h1 := Real.log_le_log hpos_q hquot_le_m
    rwa [Real.log_div (by positivity) hLL_pos.ne',
         Real.log_mul (by norm_num) (by linarith)] at h1
  have hlog_LL_lt : Real.log LL < LL / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < LL / 2)
    rw [Real.log_div hLL_pos.ne' (by norm_num)] at h1
    have hlog2_lt_1 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by positivity) (by have := Real.exp_one_gt_d9; linarith)
    linarith
  have hlog_m_sub_one : LL / 2 ≤ Real.log m - 1 := by linarith
  have hlog_fac_gt : L < Real.log (m.factorial : ℝ) := by
    have hob := log_factorial_ge hm_ge_1
    have hprod : (3 * L / LL) * (LL / 2) ≤ (m : ℝ) * (Real.log m - 1) :=
      mul_le_mul hquot_le_m hlog_m_sub_one (by positivity) (by positivity)
    have hsimp : (3 * L / LL) * (LL / 2) = (3 / 2) * L := by
      field_simp [hLL_pos.ne']
    linarith
  have hk_lt_fac_real : (k : ℝ) < (m.factorial : ℝ) := by
    by_contra hle
    push Not at hle
    have hlog_le := Real.log_le_log (by positivity) hle
    exact absurd hlog_fac_gt (not_lt_of_ge hlog_le)
  have hk_lt_fac : k < m.factorial := by exact_mod_cast hk_lt_fac_real
  have hexp_gt_two : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hprod_floor : ((2 * m.factorial : ℤ) : ℝ) ≤ Real.exp 1 * (m.factorial : ℝ) := by
    have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    push_cast
    nlinarith
  have hfl : (2 * m.factorial : ℤ) ≤ ⌊Real.exp 1 * (m.factorial : ℝ)⌋ :=
    Int.le_floor.mpr hprod_floor
  apply minorThreshold_le_of_lt (r := m + 2) (by omega)
  simp only [Nat.add_sub_cancel]
  omega

/-- Explicit upper bound $R(k) \le \lceil 3 \log k / \log \log k \rceil + 2$ for every integer
$k \ge 16$. -/
theorem minorThreshold_le_ceil_three_log_div_log_log {k : ℕ} (hk : 16 ≤ k) :
    minorThreshold k ≤ Nat.ceil (3 * Real.log k / Real.log (Real.log k)) + 2 :=
  minorThreshold_le_ceil_of_three_le (by omega)

/-- Asymptotic upper bound $R(k) = O(\log k / \log \log k)$ as $k \to \infty$. -/
theorem minorThreshold_isBigO :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ ↦ (minorThreshold k : ℝ))
      (fun k : ℕ ↦ Real.log k / Real.log (Real.log k)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, Filter.eventually_atTop.mpr ⟨16, fun k hk ↦ ?_⟩⟩
  let L : ℝ := Real.log k
  let LL : ℝ := Real.log L
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
  have h1_lt_L : 1 < L := by
    have hexp_lt : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h1 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    exact h1.trans_le (Real.log_le_log (by positivity) hk_real)
  have hLL_pos : 0 < LL := Real.log_pos h1_lt_L
  have hLL_lt_L : LL < L := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < L)
    linarith
  have h1_le_quot : 1 ≤ L / LL := ((one_lt_div hLL_pos).mpr hLL_lt_L).le
  have hle_nat := minorThreshold_le_ceil_three_log_div_log_log hk
  have hle_real : (minorThreshold k : ℝ) ≤ (Nat.ceil (3 * L / LL) : ℝ) + 2 := by
    exact_mod_cast hle_nat
  have hceil_lt : (Nat.ceil (3 * L / LL) : ℝ) < 3 * L / LL + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hquot_eq : 3 * L / LL = 3 * (L / LL) := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  change (minorThreshold k : ℝ) ≤ 6 * (L / LL)
  linarith

/-- For every integer $k \ge 16$, $m = \lfloor \frac{1}{2} \frac{\log k}{\log \log k} \rfloor$
satisfies $1 \le m$ and $\lfloor e \, m! \rfloor - 1 \le k$. -/
theorem floor_exp_mul_factorial_sub_one_le_of_floor_half {k : ℕ} (hk : 16 ≤ k) :
    1 ≤ Nat.floor ((1 / 2 : ℝ) * Real.log k / Real.log (Real.log k)) ∧
      ⌊Real.exp 1 *
        ((Nat.floor ((1 / 2 : ℝ) * Real.log k / Real.log (Real.log k))).factorial : ℝ)⌋ - 1 ≤
        (k : ℤ) := by
  let L : ℝ := Real.log k
  let LL : ℝ := Real.log L
  have hk_pos : (0 : ℝ) < k := by positivity
  have hexp_lt_3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have h1_lt_log3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt_3
  have h2_lt_L : 2 < L := by
    have h9_le : (9 : ℝ) ≤ k := by exact_mod_cast (by omega : 9 ≤ k)
    have hlog9 : Real.log 9 ≤ L := Real.log_le_log (by norm_num) h9_le
    have h9_eq : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      ring
    linarith
  have hhalf_lt_LL : (1 / 2 : ℝ) < LL := by
    have hlog2_lt : Real.log 2 < LL := Real.log_lt_log (by norm_num) h2_lt_L
    have h1_lt_2log2 : 1 < 2 * Real.log 2 := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        ring
      have h1_lt_log4 : 1 < Real.log 4 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
      linarith
    linarith
  have hLL_pos : 0 < LL := by linarith
  have hLL_lt_half_L : LL < L / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < L / 2)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have hlog2_lt_1 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (by have := Real.exp_one_gt_d9; linarith)
    linarith
  let q : ℝ := (1 / 2 : ℝ) * L / LL
  have h1_lt_q : 1 < q := by
    dsimp [q]
    rw [one_lt_div hLL_pos]
    linarith
  let m : ℕ := Nat.floor q
  have hm_ge_1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast h1_lt_q.le)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge_1
  have hm_le_q : (m : ℝ) ≤ q := Nat.floor_le (by positivity)
  have hq_lt_L : q < L := by
    dsimp [q]
    rw [div_lt_iff₀ hLL_pos]
    nlinarith
  have hlog_m_le_LL : Real.log m ≤ LL :=
    Real.log_le_log hm_pos (hm_le_q.trans hq_lt_L.le)
  have hfac_le_pow : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast Nat.factorial_le_pow m
  have hlog_fac_le : Real.log (m.factorial : ℝ) ≤ (1 / 2 : ℝ) * L := by
    have h1 : Real.log (m.factorial : ℝ) ≤ Real.log ((m : ℝ) ^ m) :=
      Real.log_le_log (by positivity) hfac_le_pow
    rw [Real.log_pow] at h1
    have h2 : (m : ℝ) * Real.log m ≤ q * LL :=
      mul_le_mul hm_le_q hlog_m_le_LL (Real.log_nonneg (by exact_mod_cast hm_ge_1)) (by positivity)
    have h3 : q * LL = (1 / 2 : ℝ) * L := by
      dsimp [q]
      field_simp [hLL_pos.ne']
    linarith
  have hexp_fac_le : Real.exp 1 * (m.factorial : ℝ) ≤ Real.exp (1 + (1 / 2 : ℝ) * L) := by
    have hfac_eq : (m.factorial : ℝ) = Real.exp (Real.log (m.factorial : ℝ)) :=
      (Real.exp_log (by positivity)).symm
    rw [hfac_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_lt_k : Real.exp (1 + (1 / 2 : ℝ) * L) < (k : ℝ) := by
    have hsq : Real.exp (1 + (1 / 2 : ℝ) * L) * Real.exp (1 + (1 / 2 : ℝ) * L) <
        (k : ℝ) * (k : ℝ) := by
      rw [← Real.exp_add, show 1 + (1 / 2 : ℝ) * L + (1 + (1 / 2 : ℝ) * L) = 2 + L by ring,
          Real.exp_add, show L = Real.log k from rfl, Real.exp_log hk_pos,
          show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hsq3 : Real.exp 1 * Real.exp 1 < 9 := by nlinarith
      have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hexp_nonneg : 0 ≤ Real.exp (1 + (1 / 2 : ℝ) * L) := (Real.exp_pos _).le
    nlinarith
  have hfloor_le : ⌊Real.exp 1 * (m.factorial : ℝ)⌋ ≤ (k : ℤ) := by
    apply (Int.floor_le_iff).mpr
    push_cast
    linarith
  change 1 ≤ m ∧ ⌊Real.exp 1 * (m.factorial : ℝ)⌋ - 1 ≤ (k : ℤ)
  exact ⟨hm_ge_1, by omega⟩

/-- For all sufficiently large $k$, $\lfloor \frac{1}{2} \frac{\log k}{\log \log k} \rfloor \ge
\frac{1}{4} \frac{\log k}{\log \log k}$. -/
theorem exists_quarter_log_div_log_log_le_floor_half :
    ∃ K₀ : ℕ, 16 ≤ K₀ ∧ ∀ k ≥ K₀,
      (1 / 4 : ℝ) * Real.log k / Real.log (Real.log k) ≤
        (Nat.floor ((1 / 2 : ℝ) * Real.log k / Real.log (Real.log k)) : ℝ) := by
  let K₀ : ℕ := max 16 (Nat.ceil (Real.exp 16))
  refine ⟨K₀, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk_exp : Real.exp 16 ≤ (k : ℝ) := by
    have hceil : Nat.ceil (Real.exp 16) ≤ k := (le_max_right 16 _).trans hk
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  let L : ℝ := Real.log k
  let LL : ℝ := Real.log L
  have h16_le_L : 16 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 16) hk_exp
    rwa [Real.log_exp] at h
  have hLL_pos : 0 < LL := Real.log_pos (by linarith)
  have hLL_lt_quarter_L : LL < L / 4 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < L / 8)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have hlog8_lt_3 : Real.log 8 < 3 := by
      rw [← Real.log_exp 3]
      have hexp3 : (8 : ℝ) < Real.exp 3 := by
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
        have := Real.exp_one_gt_d9
        nlinarith
      exact Real.log_lt_log (by norm_num) hexp3
    linarith
  let q : ℝ := (1 / 2 : ℝ) * L / LL
  have h2_lt_q : 2 < q := by
    dsimp [q]
    rw [lt_div_iff₀ hLL_pos]
    linarith
  have hfloor_gt : q - 1 < (Nat.floor q : ℝ) := Nat.sub_one_lt_floor q
  have hquarter_eq : (1 / 4 : ℝ) * L / LL = q / 2 := by dsimp [q]; ring
  linarith

end Papers.arxiv_2606_06298
