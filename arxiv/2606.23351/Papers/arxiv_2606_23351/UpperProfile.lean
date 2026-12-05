module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23351.SwitchingTransition
public import Papers.arxiv_2606_23351.UpperDichotomyCore
public import Papers.arxiv_2606_23351.UpperThresholdBranch

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Upper Fixed-Density Profile Theorem and Proof of Conjecture 1.3

Completion of the upper fixed-density semi-inducibility profile for the 4-vertex red-blue star
$S_{2,1}$ in `arXiv:2606.23351` (*Fixed-density profiles for the semi-induced 4-vertex star* by
Jinghua Deng and Jianfeng Hou), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_23351.splitGraph`, `degree_splitGraph_of_lt_b`,
  `degree_splitGraph_of_le_b_lt_m`, `degree_splitGraph_of_le_m`,
  `two_mul_card_edgeFinset_splitGraph`, `s21Count_splitGraph`, `splitProfile_le_upperProfile`:
  clique-independent-isolated split construction attaining $s(\beta) \le I(S_{2,1}, \beta)$ for
  every $\beta \in [0, 1]$.
* `Papers.arxiv_2606_23351.limsup_s21Density_le_splitProfile`,
  `upper_profile_low_density_le`, `upper_profile_low_density`,
  `upper_profile_low_density_rpow`: low-density asymptotic upper bound and exact formula for
  $I(S_{2,1}, \beta)$ on $\beta \in [0, 1/4]$ across $\beta_* = t_*^2$.
* `Papers.arxiv_2606_23351.s21Density_le_quarter_edge_ratio`, `upperProfile_le_div_four`,
  `s21Density_le_psi_tangent`, `upperProfile_le_psi`, `partialCirculantGraph`,
  `degree_partialCirculantGraph_of_lt`, `degree_partialCirculantGraph_of_le`,
  `two_mul_card_edgeFinset_partialCirculantGraph`, `s21Count_partialCirculantGraph`,
  `div_four_le_upperProfile`, `psi_le_upperProfile`, `upper_profile_dense`: unconditional dense
  upper bounds, partial circulant extremal constructions, and exact formula on $[1/4, 1]$.
* `Papers.arxiv_2606_23351.upper_profile_full`, `blmpvUpperConjecture`,
  `blmpvUpperConjecture_def`, `blmpvUpperConjecture_true`: full four-branch upper profile on
  $[0, 1]$ and confirmation of Conjecture 1.3 with witness $y = \beta_*$.

## Source correspondence

* `main.tex`:
  * Section 1:
    * Theorem 1.1 (`\label{thm:dense-upper-profile}`, lines 251--260): `upper_profile_dense`.
    * Conjecture 1.3 (`\label{conj:upper-profile}`, lines 283--296): `blmpvUpperConjecture`,
      `blmpvUpperConjecture_def`, `blmpvUpperConjecture_true`.
    * Theorem 1.4 (`\label{thm:upper-profile}`, lines 300--309): `upper_profile_low_density`,
      `upper_profile_low_density_rpow`, `upper_profile_full`.
  * Section 3 (`\label{sec:upper}`, lines 757--849): `splitGraph`, `splitProfile_le_upperProfile`,
    `limsup_s21Density_le_splitProfile`, `upper_profile_low_density_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Filter Topology

/-! ### 0. Shared Finset and Asymptotic Helpers -/

private lemma card_filter_lt_fin {k n : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  refine Finset.card_eq_of_bijective (fun a ha ↦ ⟨a, lt_of_lt_of_le ha hk⟩)
    (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2, rfl⟩)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)

private lemma sum_fin_twoClass {s n : ℕ} (hsn : s ≤ n) (f : Fin n → ℕ) (c₁ c₂ : ℕ)
    (h₁ : ∀ i : Fin n, i.1 < s → f i = c₁) (h₂ : ∀ i : Fin n, s ≤ i.1 → f i = c₂) :
    ∑ i : Fin n, f i = s * c₁ + (n - s) * c₂ := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 < s
  rw [← Finset.sum_add_sum_compl S f]
  have hs1 : ∑ i ∈ S, f i = s * c₁ := by
    rw [Finset.sum_congr rfl fun i hi ↦ h₁ i (Finset.mem_filter.mp hi).2,
      Finset.sum_const, card_filter_lt_fin hsn, smul_eq_mul]
  have hs2 : ∑ i ∈ Sᶜ, f i = (n - s) * c₂ := by
    rw [Finset.sum_congr rfl fun i hi ↦
        h₂ i (not_lt.mp (by simpa [S] using Finset.mem_compl.mp hi)),
      Finset.sum_const, Finset.card_compl, Fintype.card_fin, card_filter_lt_fin hsn, smul_eq_mul]
  rw [hs1, hs2]

private lemma sum_fin_threeClass_split {b m n : ℕ} (hbm : b ≤ m) (hmn : m ≤ n)
    (f : Fin n → ℕ) (cB cM cC : ℕ)
    (hB : ∀ i : Fin n, i.1 < b → f i = cB)
    (hM : ∀ i : Fin n, b ≤ i.1 → i.1 < m → f i = cM)
    (hC : ∀ i : Fin n, m ≤ i.1 → f i = cC) :
    ∑ i : Fin n, f i = b * cB + (m - b) * cM + (n - m) * cC := by
  let B : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 < b
  let M : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 < m
  have hBM : B ⊆ M := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hbm⟩
  rw [← Finset.sum_add_sum_compl M f, ← Finset.sum_sdiff hBM]
  have hsB : ∑ i ∈ B, f i = b * cB := by
    rw [Finset.sum_congr rfl fun i hi ↦ hB i (Finset.mem_filter.mp hi).2,
      Finset.sum_const, card_filter_lt_fin (hbm.trans hmn), smul_eq_mul]
  have hsM : ∑ i ∈ M \ B, f i = (m - b) * cM := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨hiM, hiB⟩ := Finset.mem_sdiff.mp hi
        exact hM i (not_lt.mp (by simpa [B] using hiB)) (Finset.mem_filter.mp hiM).2,
      Finset.sum_const, Finset.card_sdiff_of_subset hBM, card_filter_lt_fin hmn,
      card_filter_lt_fin (hbm.trans hmn), smul_eq_mul]
  have hsC : ∑ i ∈ Mᶜ, f i = (n - m) * cC := by
    rw [Finset.sum_congr rfl fun i hi ↦
        hC i (not_lt.mp (by simpa [M] using Finset.mem_compl.mp hi)),
      Finset.sum_const, Finset.card_compl, Fintype.card_fin, card_filter_lt_fin hmn, smul_eq_mul]
  rw [hsB, hsM, hsC]
  ring

private lemma edge_ratio_mem_Icc_of_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h2m : 2 * G.edgeFinset.card ≤ n * n := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, n :=
            Finset.sum_le_sum fun v _ ↦ by
              have hlt := G.degree_lt_card_verts v
              rw [Fintype.card_fin] at hlt
              exact hlt.le
        _ = n * n := by simp
    have h2mR : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      simpa [sq] using (show ((2 * G.edgeFinset.card : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) by
        exact_mod_cast h2m)
    exact ⟨by positivity, (div_le_one (by positivity)).mpr h2mR⟩

private lemma tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_floor_mul_div_nat {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun n : ℕ ↦ ((Nat.floor (q * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 q) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_nat 1))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
    linarith [Nat.lt_floor_add_one (q * (n : ℝ))]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (mul_nonneg hq (Nat.cast_nonneg n)))

private lemma tendsto_nat_div_self :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (Nat.cast_pos.mpr (by omega : 0 < n)).ne').symm

private lemma tendsto_two_mul_floor_div_nat {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun n : ℕ ↦ ((2 * Nat.floor (q * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (2 * q)) := by
  have h2 := (tendsto_floor_mul_div_nat hq).const_mul 2
  refine h2.congr fun n ↦ ?_
  push_cast
  ring

private lemma tendsto_nat_div_of_sub_le {f g : ℕ → ℕ} {q : ℝ} (c : ℕ)
    (hf : Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (𝓝 q))
    (hbds : ∀ n : ℕ, f n ≤ g n + c ∧ g n ≤ f n) :
    Tendsto (fun n : ℕ ↦ (g n : ℝ) / (n : ℝ)) atTop (𝓝 q) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hf.sub (tendsto_const_div_nat (c : ℝ))) hf ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (f n : ℝ) ≤ (g n : ℝ) + (c : ℝ) := by exact_mod_cast (hbds n).1
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hbds n).2) hn_pos.le

private lemma tendsto_phiNat_div_cube_eventually {d : ℕ → ℕ} {q : ℝ}
    (hd_le : ∀ᶠ n : ℕ in atTop, d n ≤ n)
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ ↦ (phiNat n (d n) : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 (q ^ 2 * (1 - q))) := by
  have hd_pred : Tendsto (fun n : ℕ ↦ ((d n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 q) :=
    tendsto_nat_div_of_sub_le 1 hd fun _ ↦ ⟨by omega, by omega⟩
  have hnd : Tendsto (fun n : ℕ ↦ ((n - d n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - q)) := by
    refine (tendsto_const_nhds.sub hd).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hd_le] with n hn hdn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    rw [Nat.cast_sub hdn]
    field_simp
  have hnd_pred :
      Tendsto (fun n : ℕ ↦ ((n - 1 - d n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - q)) :=
    tendsto_nat_div_of_sub_le 1 hnd fun _ ↦ ⟨by omega, by omega⟩
  have hprod : Tendsto
      (fun n : ℕ ↦ ((d n : ℝ) / (n : ℝ)) * (((d n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (((n - 1 - d n : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 (q ^ 2 * (1 - q))) := by
    simpa only [sq] using (hd.mul hd_pred).mul hnd_pred
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  rw [phiNat_apply, Nat.cast_mul, Nat.cast_mul]
  field_simp

private lemma le_upperProfile_of_two_mul_div_sq {β L : ℝ}
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hL : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    L ≤ upperProfile β := by
  rw [upperProfile_def]
  have hcard : Tendsto (fun n : ℕ ↦ Fintype.card (Fin n)) atTop atTop :=
    (funext Fintype.card_fin : (fun n : ℕ ↦ Fintype.card (Fin n)) = id) ▸ tendsto_id
  have hβ' := (SimpleGraph.tendsto_edgeDensityNormalized_iff_two_mul_div_sq G hcard).mpr
    (by simpa only [Fintype.card_fin] using hβ)
  exact SimpleGraph.le_upperSemiInducibility_of_tendsto s21Star G hβ'
    (by simpa only [s21Density_def] using hL)

private lemma upperProfile_le_of_limsup {β c : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj],
      Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β) →
      Filter.limsup (fun n : ℕ ↦ s21Density (G n)) atTop ≤ c) :
    upperProfile β ≤ c := by
  rw [upperProfile_def]
  refine SimpleGraph.upperSemiInducibility_le_of_forall s21Star hβ fun G _ hGβ L hGL ↦ ?_
  have hcard : Tendsto (fun n : ℕ ↦ Fintype.card (Fin n)) atTop atTop :=
    (funext Fintype.card_fin : (fun n : ℕ ↦ Fintype.card (Fin n)) = id) ▸ tendsto_id
  have hβ' := (SimpleGraph.tendsto_edgeDensityNormalized_iff_two_mul_div_sq G hcard).mp hGβ
  have hGL' : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L) := by
    simpa only [s21Density_def] using hGL
  exact hGL'.limsup_eq ▸ hc G (by simpa only [Fintype.card_fin] using hβ')

/-! ### 1. Split-Graph Construction and Lower Bound $s(\beta) \le I(S_{2,1}, \beta)$ -/

/-- Split-plus-isolated graph on `Fin n` with clique $Y = \{i : i < b\}$, independent set
$X = \{i : b \le i < m\}$ complete to $Y$, and isolated vertices $Z = \{i : m \le i\}$. -/
def splitGraph (b m n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.1 < b ∧ j.1 < m) ∨ (j.1 < b ∧ i.1 < m))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem splitGraph_adj_def (b m n : ℕ) (i j : Fin n) :
    (splitGraph b m n).Adj i j =
      (i ≠ j ∧ ((i.1 < b ∧ j.1 < m) ∨ (j.1 < b ∧ i.1 < m))) := by rfl

@[simp, grind =]
theorem splitGraph_adj (b m n : ℕ) {i j : Fin n} :
    (splitGraph b m n).Adj i j ↔
      i ≠ j ∧ ((i.1 < b ∧ j.1 < m) ∨ (j.1 < b ∧ i.1 < m)) := Iff.rfl

/-- Decidability of adjacency in `splitGraph b m n`. -/
instance instDecidableRelSplitGraphAdj (b m n : ℕ) :
    DecidableRel (splitGraph b m n).Adj := fun _ _ ↦
  decidable_of_iff' _ (splitGraph_adj b m n)

/-- Every vertex $i$ in the clique $Y = \{i < b\}$ of `splitGraph b m n` has degree $m - 1$
when $b \le m \le n$. -/
theorem degree_splitGraph_of_lt_b {b m n : ℕ} (hbm : b ≤ m) (hmn : m ≤ n)
    {i : Fin n} (hi : i.1 < b) :
    (splitGraph b m n).degree i = m - 1 := by
  let M : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < m
  have him : i.1 < m := lt_of_lt_of_le hi hbm
  have hnf : (splitGraph b m n).neighborFinset i = M.erase i := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, splitGraph_adj, M, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, ⟨_, hjm⟩ | ⟨hjb, _⟩⟩
      · exact ⟨hne.symm, hjm⟩
      · exact ⟨hne.symm, lt_of_lt_of_le hjb hbm⟩
    · rintro ⟨hne, hjm⟩
      exact ⟨hne.symm, Or.inl ⟨hi, hjm⟩⟩
  rw [SimpleGraph.degree, hnf,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩),
    card_filter_lt_fin hmn]

/-- Every vertex $i$ in the independent side $X = \{b \le i < m\}$ of `splitGraph b m n` has
degree $b$ when $b \le m \le n$. -/
theorem degree_splitGraph_of_le_b_lt_m {b m n : ℕ} (hbm : b ≤ m) (hmn : m ≤ n)
    {i : Fin n} (hib : b ≤ i.1) (him : i.1 < m) :
    (splitGraph b m n).degree i = b := by
  let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < b
  have hnf : (splitGraph b m n).neighborFinset i = B := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, splitGraph_adj, B, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨hib', _⟩ | ⟨hjb, _⟩⟩
      · omega
      · exact hjb
    · intro hjb
      exact ⟨fun heq ↦ by subst heq; omega, Or.inr ⟨hjb, him⟩⟩
  rw [SimpleGraph.degree, hnf, card_filter_lt_fin (hbm.trans hmn)]

/-- Every vertex $i$ in the isolated set $Z = \{m \le i\}$ of `splitGraph b m n` has degree $0$
when $b \le m$. -/
theorem degree_splitGraph_of_le_m {b m n : ℕ} (hbm : b ≤ m) {i : Fin n} (him : m ≤ i.1) :
    (splitGraph b m n).degree i = 0 := by
  have hnf : (splitGraph b m n).neighborFinset i = ∅ := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, splitGraph_adj, Finset.notMem_empty, iff_false,
      not_and, not_or]
    intro _
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [SimpleGraph.degree, hnf, Finset.card_empty]

/-- Exact twice-edge count of `splitGraph b m n` for $b \le m \le n$. -/
theorem two_mul_card_edgeFinset_splitGraph {b m n : ℕ} (hbm : b ≤ m) (hmn : m ≤ n) :
    2 * (splitGraph b m n).edgeFinset.card = b * (m - 1) + (m - b) * b := by
  rw [← (splitGraph b m n).sum_degrees_eq_twice_card_edges]
  have h := sum_fin_threeClass_split hbm hmn (fun i ↦ (splitGraph b m n).degree i) (m - 1) b 0
    (fun _ hi ↦ degree_splitGraph_of_lt_b hbm hmn hi)
    (fun _ hib him ↦ degree_splitGraph_of_le_b_lt_m hbm hmn hib him)
    (fun _ him ↦ degree_splitGraph_of_le_m hbm him)
  simpa using h

/-- Exact semi-induced $S_{2,1}$-copy count of `splitGraph b m n` for $b \le m \le n$. -/
theorem s21Count_splitGraph {b m n : ℕ} (hbm : b ≤ m) (hmn : m ≤ n) :
    s21Count (splitGraph b m n) = b * phiNat n (m - 1) + (m - b) * phiNat n b := by
  rw [s21Count_eq_sum_phiNat, Fintype.card_fin]
  have h := sum_fin_threeClass_split hbm hmn
    (fun i ↦ phiNat n ((splitGraph b m n).degree i)) (phiNat n (m - 1)) (phiNat n b) 0
    (fun _ hi ↦ by rw [degree_splitGraph_of_lt_b hbm hmn hi])
    (fun _ hib him ↦ by rw [degree_splitGraph_of_le_b_lt_m hbm hmn hib him])
    (fun _ him ↦ by rw [degree_splitGraph_of_le_m hbm him, phiNat_apply]; simp)
  simpa using h

/-- Lower bound on the upper fixed-density profile via the split-graph construction: for every
$\beta \in [0, 1]$, $s(\beta) \le I(S_{2,1}, \beta)$. -/
theorem splitProfile_le_upperProfile {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    splitProfile β ≤ upperProfile β := by
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_eq⟩ := exists_mem_splitFeasibleSet_eq_splitProfile hβ
  rw [mem_splitFeasibleSet_iff] at hxy_mem
  obtain ⟨hx0, hy0, hxy1, hbeta⟩ := hxy_mem
  dsimp only at hx0 hy0 hxy1 hbeta hxy_eq
  let b : ℕ → ℕ := fun n ↦ Nat.floor (y * (n : ℝ))
  let a : ℕ → ℕ := fun n ↦ Nat.floor (x * (n : ℝ))
  let m : ℕ → ℕ := fun n ↦ b n + a n
  have hbm : ∀ n : ℕ, b n ≤ m n := fun n ↦ Nat.le_add_right _ _
  have hmn : ∀ n : ℕ, m n ≤ n := fun n ↦ by
    have hb_le : (b n : ℝ) ≤ y * (n : ℝ) := Nat.floor_le (mul_nonneg hy0 (Nat.cast_nonneg n))
    have ha_le : (a n : ℝ) ≤ x * (n : ℝ) := Nat.floor_le (mul_nonneg hx0 (Nat.cast_nonneg n))
    have hm_le : (m n : ℝ) ≤ (n : ℝ) := by
      calc (m n : ℝ) = (b n : ℝ) + (a n : ℝ) := Nat.cast_add _ _
        _ ≤ y * (n : ℝ) + x * (n : ℝ) := add_le_add hb_le ha_le
        _ = (x + y) * (n : ℝ) := by ring
        _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hxy1 (Nat.cast_nonneg n)
        _ = (n : ℝ) := one_mul _
    exact_mod_cast hm_le
  have hb_lim : Tendsto (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) atTop (𝓝 y) :=
    tendsto_floor_mul_div_nat hy0
  have ha_lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) atTop (𝓝 x) :=
    tendsto_floor_mul_div_nat hx0
  have hm_lim : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 (x + y)) := by
    have hsum : Tendsto (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ) + (a n : ℝ) / (n : ℝ))
        atTop (𝓝 (y + x)) := hb_lim.add ha_lim
    rw [add_comm y x] at hsum
    refine hsum.congr fun n ↦ ?_
    simp [m, Nat.cast_add, add_div]
  have hm_pred_lim : Tendsto (fun n : ℕ ↦ ((m n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (x + y)) :=
    tendsto_nat_div_of_sub_le 1 hm_lim fun _ ↦ ⟨by omega, by omega⟩
  let G : ∀ n : ℕ, SimpleGraph (Fin n) := fun n ↦ splitGraph (b n) (m n) n
  have hGβ :
      Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β) := by
    have hprod := (hb_lim.mul hm_pred_lim).add (ha_lim.mul hb_lim)
    have hval : y * (x + y) + x * y = β := by linarith
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    have hnat := two_mul_card_edgeFinset_splitGraph (hbm n) (hmn n)
    have hsub : m n - b n = a n := Nat.add_sub_cancel_left (b n) (a n)
    rw [hsub] at hnat
    have hcast : 2 * ((G n).edgeFinset.card : ℝ) =
        (b n : ℝ) * ((m n - 1 : ℕ) : ℝ) + (a n : ℝ) * (b n : ℝ) := by
      simpa [G, Nat.cast_add, Nat.cast_mul] using congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
    rw [hcast]
    field_simp
  have hGL : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 (splitProfile β)) := by
    have hphi_m := tendsto_phiNat_div_cube_eventually
      (Filter.Eventually.of_forall fun n ↦ (Nat.sub_le _ _).trans (hmn n)) hm_pred_lim
    have hphi_b := tendsto_phiNat_div_cube_eventually
      (Filter.Eventually.of_forall fun n ↦ (hbm n).trans (hmn n)) hb_lim
    have hsum := (hb_lim.mul hphi_m).add (ha_lim.mul hphi_b)
    have hval : y * ((x + y) ^ 2 * (1 - (x + y))) + x * (y ^ 2 * (1 - y)) = splitProfile β := by
      rw [← hxy_eq, splitObj_apply]
      ring
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    rw [s21Density_eq_div, Fintype.card_fin]
    have hnat := s21Count_splitGraph (hbm n) (hmn n)
    have hsub : m n - b n = a n := Nat.add_sub_cancel_left (b n) (a n)
    rw [hsub] at hnat
    have hcast : (s21Count (G n) : ℝ) =
        (b n : ℝ) * (phiNat n (m n - 1) : ℝ) + (a n : ℝ) * (phiNat n (b n) : ℝ) := by
      simpa [G, Nat.cast_add, Nat.cast_mul] using congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
    rw [hcast]
    field_simp
  exact le_upperProfile_of_two_mul_div_sq G hGβ hGL

/-! ### 2. Low-Density Asymptotic Upper Bound and Theorem 1.4 -/

/-- Global low-density asymptotic upper bound: for $\beta \in [0, 1/4]$ and any sequence $(G_n)$
on `Fin n` with $2 e(G_n) / n^2 \to \beta$, $\limsup_{n \to \infty} p(S_{2,1}, G_n) \le s(\beta)$.
-/
theorem limsup_s21Density_le_splitProfile {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4))
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hβ_lim : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β)) :
    Filter.limsup (fun n : ℕ ↦ s21Density (G n)) atTop ≤ splitProfile β := by
  let βn : ℕ → ℝ := fun n ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  have hβn_mem : ∀ n : ℕ, βn n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ edge_ratio_mem_Icc_of_fin (G n)
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1, hβ.2.trans (by norm_num)⟩
  have hcobu : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ s21Density (G n)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) <|
      Filter.Eventually.of_forall fun n ↦ by
        rw [s21Density_def]; exact SimpleGraph.semiInducedDensity_nonneg s21Star (G n)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_splitProfile β hβ_Icc) (ε / 3) (by positivity)
  have hev_β : ∀ᶠ n : ℕ in atTop, dist (βn n) β < δ / 2 :=
    (Metric.tendsto_atTop.mp hβ_lim (δ / 2) (half_pos hδ)).elim fun N hN ↦
      eventually_atTop.mpr ⟨N, hN⟩
  have hev_3 : ∀ᶠ n : ℕ in atTop, (3 : ℝ) / (n : ℝ) < δ / 2 :=
    (tendsto_const_div_nat 3).eventually (gt_mem_nhds (half_pos hδ))
  have hev_15 : ∀ᶠ n : ℕ in atTop, (15 : ℝ) / (n : ℝ) < ε / 3 :=
    (tendsto_const_div_nat 15).eventually (gt_mem_nhds (by positivity))
  have hpen_core : ∀ᶠ n : ℕ in atTop, max (0 : ℝ) (2 * √(βn n) - 1) < ε / 3 := by
    have hcont_pen : Continuous (fun x : ℝ ↦ max (0 : ℝ) (2 * √x - 1)) := by fun_prop
    have hzero : max (0 : ℝ) (2 * √β - 1) = 0 := max_eq_left <| by
      have hs0 : 0 ≤ √β := Real.sqrt_nonneg β
      have hsq : (√β) ^ 2 = β := Real.sq_sqrt hβ.1
      nlinarith [hβ.2]
    have hlim_pen : Tendsto (fun n : ℕ ↦ max (0 : ℝ) (2 * √(βn n) - 1)) atTop (𝓝 0) := by
      have hpen := (hcont_pen.tendsto β).comp hβ_lim
      rwa [hzero] at hpen
    exact hlim_pen.eventually (gt_mem_nhds (by positivity))
  have hpen_thresh :
      ∀ᶠ n : ℕ in atTop, max (0 : ℝ) (βn n - 1 / 4 + 1 / (n : ℝ)) ^ 2 < ε / 3 := by
    have harg : Tendsto (fun n : ℕ ↦ βn n - 1 / 4 + 1 / (n : ℝ)) atTop (𝓝 (β - 1 / 4)) := by
      simpa only [add_zero] using (hβ_lim.sub tendsto_const_nhds).add (tendsto_const_div_nat 1)
    have hcont_sq : Continuous (fun x : ℝ ↦ max (0 : ℝ) x ^ 2) := by fun_prop
    have hzero : max (0 : ℝ) (β - 1 / 4) ^ 2 = 0 := by
      rw [max_eq_left (by linarith [hβ.2])]; norm_num
    have hlim_sq :
        Tendsto (fun n : ℕ ↦ max (0 : ℝ) (βn n - 1 / 4 + 1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hzero] using (hcont_sq.tendsto (β - 1 / 4)).comp harg
    exact hlim_sq.eventually (gt_mem_nhds (by positivity))
  refine Filter.limsup_le_of_le hcobu ?_
  filter_upwards [eventually_ge_atTop 1, hev_β, hev_3, hev_15, hpen_core, hpen_thresh] with
    n hn hβ_close h3 h15 hpc hpt
  have hn_pos : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨Gstar, inst, hcard_eq, hcnt_le, hchosen⟩ := exists_isChosenUpperExtremal (G n)
  let _ : DecidableRel Gstar.Adj := inst
  have hdens_le : s21Density (G n) ≤ s21Density Gstar := by
    rw [s21Density_eq_div, s21Density_eq_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt_le) (by positivity)
  have hβstar_eq : 2 * (Gstar.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 = βn n := by
    dsimp only [βn]; rw [hcard_eq]
  rcases upper_dichotomy Gstar hchosen with hT | hcore
  · have hbd := threshold_s21Density_le_splitProfile_add_err hT hn_pos
    dsimp only at hbd
    rw [Fintype.card_fin, hβstar_eq] at hbd
    obtain ⟨γ, hγ_mem, hγ_dist, hz2_le, hs21_bd⟩ := hbd
    set z : ℝ := (thresholdCliqueSize Gstar : ℝ) / (n : ℝ)
    have hz1 : z ≤ 1 := (div_le_one hnR_pos).mpr <|
      Nat.cast_le.mpr ((thresholdCliqueSize_le_card Gstar).trans_eq (Fintype.card_fin n))
    have hdist_γ : dist γ β < δ := by
      calc dist γ β ≤ dist γ (βn n) + dist (βn n) β := dist_triangle _ _ _
        _ = |γ - βn n| + dist (βn n) β := by rw [Real.dist_eq]
        _ < δ / 2 + δ / 2 := add_lt_add (lt_of_le_of_lt hγ_dist h3) hβ_close
        _ = δ := add_halves δ
    have hsplit_close : splitProfile γ ≤ splitProfile β + ε / 3 := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hcont hγ_mem hdist_γ)).2]
    have hmax_le : max (0 : ℝ) (z - 1 / 2) ≤ max (0 : ℝ) (βn n - 1 / 4 + 1 / (n : ℝ)) := by
      refine max_le (le_max_left _ _) ?_
      by_cases hzh : z ≤ 1 / 2
      · exact (show z - 1 / 2 ≤ 0 by linarith).trans (le_max_left _ _)
      · have hsq : z - 1 / 2 ≤ z ^ 2 - 1 / 4 := by nlinarith
        have hz_div : z / (n : ℝ) ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hz1 hnR_pos.le
        exact (show z - 1 / 2 ≤ βn n - 1 / 4 + 1 / (n : ℝ) by linarith).trans (le_max_right _ _)
    have hmax_sq := pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
    linarith
  · have hbd := s21Density_le_quasiCliqueProfile_add Gstar hn_pos hcore
    dsimp only at hbd
    rw [Fintype.card_fin, hβstar_eq] at hbd
    have hqc_le : quasiCliqueProfile (βn n) ≤ splitProfile (βn n) :=
      quasiCliqueProfile_le_splitProfile (hβn_mem n)
    have hsplit_close : splitProfile (βn n) ≤ splitProfile β + ε / 3 := by
      have hdist_β : dist (βn n) β < δ := lt_trans hβ_close (half_lt_self hδ)
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hcont (hβn_mem n) hdist_β)).2]
    have h2_le_15 : (2 : ℝ) / (n : ℝ) ≤ 15 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hnR_pos.le
    linarith

/-- Upper bound $I(S_{2,1}, \beta) \le s(\beta)$ for every $\beta \in [0, 1/4]$. -/
theorem upper_profile_low_density_le {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    upperProfile β ≤ splitProfile β :=
  upperProfile_le_of_limsup ⟨hβ.1, hβ.2.trans (by norm_num)⟩ fun G _ hGβ ↦
    limsup_s21Density_le_splitProfile hβ G hGβ

/-- **Theorem 1.4**: exact low-density upper profile
$I(S_{2,1}, \beta)$ for $\beta \in [0, 1/4]$, expressed with `quasiCliqueProfile`. -/
theorem upper_profile_low_density :
    ∀ β ∈ Set.Icc (0 : ℝ) (1 / 4),
      upperProfile β = if β ≤ betaStar then splitProfile β else quasiCliqueProfile β := by
  intro β hβ
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.1, hβ.2.trans (by norm_num)⟩
  rw [le_antisymm (upper_profile_low_density_le hβ) (splitProfile_le_upperProfile hβ_Icc)]
  exact splitProfile_eq_ite_on_low hβ

/-- **Theorem 1.4**: exact low-density upper profile
$I(S_{2,1}, \beta)$ for $\beta \in [0, 1/4]$, written with $\beta^{3/2}(1 - \sqrt{\beta})$. -/
theorem upper_profile_low_density_rpow :
    ∀ β ∈ Set.Icc (0 : ℝ) (1 / 4),
      upperProfile β =
        if β ≤ betaStar then splitProfile β else β ^ (3 / 2 : ℝ) * (1 - √β) := by
  intro β hβ
  rw [upper_profile_low_density β hβ]
  split_ifs with h
  · rfl
  · exact quasiCliqueProfile_eq_rpow hβ.1

/-! ### 3. Dense Upper Profile (Theorem 1.1) and Partial Circulant Construction -/

private lemma phiNat_mul_four_le (n d : ℕ) : 4 * phiNat n d ≤ d * n ^ 2 := by
  rw [phiNat_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rcases le_or_gt (n - 1) d with hge | hlt
    · have h0 : n - 1 - d = 0 := by omega
      simp [h0]
    · have hsum : (d - 1) + (n - 1 - d) ≤ n := by omega
      have h4ab_Z : 4 * ((d - 1 : ℕ) : ℤ) * ((n - 1 - d : ℕ) : ℤ) ≤
          (((d - 1 : ℕ) : ℤ) + ((n - 1 - d : ℕ) : ℤ)) ^ 2 := by
        nlinarith [sq_nonneg (((d - 1 : ℕ) : ℤ) - ((n - 1 - d : ℕ) : ℤ))]
      have h4ab : 4 * (d - 1) * (n - 1 - d) ≤ ((d - 1) + (n - 1 - d)) ^ 2 := by
        exact_mod_cast h4ab_Z
      have hsq : ((d - 1) + (n - 1 - d)) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hsum 2
      have hle : 4 * ((d - 1) * (n - 1 - d)) ≤ n ^ 2 := by linarith
      calc 4 * (d * (d - 1) * (n - 1 - d)) = d * (4 * ((d - 1) * (n - 1 - d))) := by ring
        _ ≤ d * n ^ 2 := Nat.mul_le_mul_left d hle

/-- Unconditional middle-density bound: for every nonempty finite graph $G$ on $n = |V|$
vertices, $p(S_{2,1}, G) \le \frac{1}{4} \cdot \frac{2e(G)}{n^2}$. -/
theorem s21Density_le_quarter_edge_ratio {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) :
    s21Density G ≤ (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ 2) / 4 := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcnt_nat : 4 * s21Count G ≤ 2 * G.edgeFinset.card * n ^ 2 := by
    rw [s21Count_eq_sum_phiNat, Finset.mul_sum, ← G.sum_degrees_eq_twice_card_edges,
      Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ ↦ phiNat_mul_four_le n (G.degree v)
  have hcnt_real : (4 : ℝ) * (s21Count G : ℝ) ≤
      2 * (G.edgeFinset.card : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hcnt_nat
  rw [s21Density_eq_div]
  change (s21Count G : ℝ) / (n : ℝ) ^ 4 ≤ (2 * (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2) / 4
  have hdiv : (s21Count G : ℝ) / (n : ℝ) ^ 4 ≤
      (2 * (G.edgeFinset.card : ℝ) * (n : ℝ) ^ 2) / (4 * (n : ℝ) ^ 4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
    nlinarith
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine hdiv.trans_eq ?_
  field_simp

/-- Upper bound $I(S_{2,1}, \beta) \le \beta / 4$ for every $\beta \in [0, 1]$. -/
theorem upperProfile_le_div_four {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    upperProfile β ≤ β / 4 := by
  refine upperProfile_le_of_limsup hβ fun G _ hGβ ↦ ?_
  have hrhs : Tendsto (fun n : ℕ ↦ (2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) / 4)
      atTop (𝓝 (β / 4)) := hGβ.div_const 4
  have hcobu : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ s21Density (G n)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) <|
      Filter.Eventually.of_forall fun n ↦ by
        rw [s21Density_def]; exact SimpleGraph.semiInducedDensity_nonneg s21Star (G n)
  have hev : (fun n : ℕ ↦ s21Density (G n)) ≤ᶠ[atTop]
      fun n : ℕ ↦ (2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) / 4 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbd := s21Density_le_quarter_edge_ratio (G n) (by rw [Fintype.card_fin]; omega)
    simpa only [Fintype.card_fin] using hbd
  exact (Filter.limsup_le_limsup hev hcobu hrhs.isBoundedUnder_le).trans_eq hrhs.limsup_eq

/-- Unconditional high-density tangent bound: for any $\beta \in [1/2, 1]$ and any nonempty finite
graph $G$ on $n = |V|$ vertices,
$p(S_{2,1}, G) \le \psi(\beta) + (2\beta - 3\beta^2)\left(\frac{2e(G)}{n^2} - \beta\right)$. -/
theorem s21Density_le_psi_tangent {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card V) {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) :
    s21Density G ≤
      psi β + (2 * β - 3 * β ^ 2) *
        (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ 2 - β) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hphi_le : ∀ v : V,
      (phiNat n (G.degree v) : ℝ) / (n : ℝ) ^ 3 ≤ psi ((G.degree v : ℝ) / (n : ℝ)) := by
    intro v
    have hdn : G.degree v ≤ n := (G.degree_lt_card_verts v).le
    have hnat : phiNat n (G.degree v) ≤ G.degree v ^ 2 * (n - G.degree v) := by
      rw [phiNat_apply, sq, Nat.sub_right_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
    have hcast : (phiNat n (G.degree v) : ℝ) ≤
        (G.degree v : ℝ) ^ 2 * ((n : ℝ) - (G.degree v : ℝ)) := by
      have hc : ((phiNat n (G.degree v) : ℕ) : ℝ) ≤
          ((G.degree v ^ 2 * (n - G.degree v) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hdn] at hc
    have hdiv := div_le_div_of_nonneg_right hcast (by positivity : 0 ≤ (n : ℝ) ^ 3)
    refine hdiv.trans_eq ?_
    rw [psi_apply]
    field_simp
  have hpsi_tan : ∀ y : ℝ, 0 ≤ y →
      psi y ≤ psi β + (2 * β - 3 * β ^ 2) * (y - β) := by
    intro y hy
    have hid : psi y - (psi β + (2 * β - 3 * β ^ 2) * (y - β)) =
        -(y - β) ^ 2 * (y + 2 * β - 1) := by
      rw [psi_apply, psi_apply]
      ring
    have hnonpos : -(y - β) ^ 2 * (y + 2 * β - 1) ≤ 0 := by
      have hfac1 : 0 ≤ (y - β) ^ 2 := sq_nonneg _
      have hfac2 : 0 ≤ y + 2 * β - 1 := by linarith [hβ.1]
      nlinarith
    linarith
  have hsum_bd :
      ∑ v : V, (1 / (n : ℝ)) * ((phiNat n (G.degree v) : ℝ) / (n : ℝ) ^ 3) ≤
        ∑ v : V, (1 / (n : ℝ)) *
          (psi β + (2 * β - 3 * β ^ 2) * ((G.degree v : ℝ) / (n : ℝ) - β)) := by
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (hphi_le v).trans (hpsi_tan _ (by positivity))
  have hlhs : s21Density G =
      ∑ v : V, (1 / (n : ℝ)) * ((phiNat n (G.degree v) : ℝ) / (n : ℝ) ^ 3) := by
    rw [s21Density_eq_div, s21Count_eq_sum_phiNat, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hdeg_sum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hrhs :
      (∑ v : V, (1 / (n : ℝ)) *
          (psi β + (2 * β - 3 * β ^ 2) * ((G.degree v : ℝ) / (n : ℝ) - β))) =
        psi β + (2 * β - 3 * β ^ 2) *
          (2 * (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 - β) := by
    have h1 : (∑ _v : V, (1 / (n : ℝ)) * (psi β - (2 * β - 3 * β ^ 2) * β)) =
        psi β - (2 * β - 3 * β ^ 2) * β := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (n : ℝ) * ((1 / (n : ℝ)) * _) = _
      field_simp
    have h2 : (∑ v : V, (1 / (n : ℝ)) * ((2 * β - 3 * β ^ 2) * ((G.degree v : ℝ) / (n : ℝ)))) =
        (2 * β - 3 * β ^ 2) * (2 * (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2) := by
      have hterm : ∀ v : V, (1 / (n : ℝ)) * ((2 * β - 3 * β ^ 2) * ((G.degree v : ℝ) / (n : ℝ))) =
          ((2 * β - 3 * β ^ 2) / (n : ℝ) ^ 2) * (G.degree v : ℝ) := fun v ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum, hdeg_sum]
      ring
    have hsplit : (∑ v : V, (1 / (n : ℝ)) *
          (psi β + (2 * β - 3 * β ^ 2) * ((G.degree v : ℝ) / (n : ℝ) - β))) =
        (∑ _v : V, (1 / (n : ℝ)) * (psi β - (2 * β - 3 * β ^ 2) * β)) +
          ∑ v : V, (1 / (n : ℝ)) * ((2 * β - 3 * β ^ 2) * ((G.degree v : ℝ) / (n : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsplit, h1, h2]
    ring
  rw [hlhs, ← hrhs]
  exact hsum_bd

/-- Upper bound $I(S_{2,1}, \beta) \le \beta^2 (1 - \beta)$ for every $\beta \in [1/2, 1]$. -/
theorem upperProfile_le_psi {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) :
    upperProfile β ≤ β ^ 2 * (1 - β) := by
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  refine upperProfile_le_of_limsup hβ_Icc fun G _ hGβ ↦ ?_
  have hrhs : Tendsto (fun n : ℕ ↦
      psi β + (2 * β - 3 * β ^ 2) * (2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2 - β))
      atTop (𝓝 (β ^ 2 * (1 - β))) := by
    have hlim := (tendsto_const_nhds (x := psi β)).add
      ((tendsto_const_nhds (x := 2 * β - 3 * β ^ 2)).mul
        (hGβ.sub (tendsto_const_nhds (x := β))))
    simpa only [sub_self, mul_zero, add_zero, psi_apply] using hlim
  have hcobu : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ s21Density (G n)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) <|
      Filter.Eventually.of_forall fun n ↦ by
        rw [s21Density_def]; exact SimpleGraph.semiInducedDensity_nonneg s21Star (G n)
  have hev : (fun n : ℕ ↦ s21Density (G n)) ≤ᶠ[atTop] fun n : ℕ ↦
      psi β + (2 * β - 3 * β ^ 2) * (2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2 - β) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbd := s21Density_le_psi_tangent (G n) (by rw [Fintype.card_fin]; omega) hβ
    simpa only [Fintype.card_fin] using hbd
  exact (Filter.limsup_le_limsup hev hcobu hrhs.isBoundedUnder_le).trans_eq hrhs.limsup_eq

/-- Partial circulant graph on `Fin n`: a $2k$-regular circulant graph on $\{0, \dots, s - 1\}$
together with isolated vertices $\{s, \dots, n - 1\}$. -/
def partialCirculantGraph (s k n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.1 < s ∧ j.1 < s ∧
    ((j.1 + s - i.1) % s ≤ k ∨ (i.1 + s - j.1) % s ≤ k)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem partialCirculantGraph_adj_def (s k n : ℕ) (i j : Fin n) :
    (partialCirculantGraph s k n).Adj i j =
      (i ≠ j ∧ i.1 < s ∧ j.1 < s ∧
        ((j.1 + s - i.1) % s ≤ k ∨ (i.1 + s - j.1) % s ≤ k)) := by rfl

@[simp, grind =]
theorem partialCirculantGraph_adj (s k n : ℕ) {i j : Fin n} :
    (partialCirculantGraph s k n).Adj i j ↔
      i ≠ j ∧ i.1 < s ∧ j.1 < s ∧
        ((j.1 + s - i.1) % s ≤ k ∨ (i.1 + s - j.1) % s ≤ k) := Iff.rfl

/-- Decidability of adjacency in `partialCirculantGraph s k n`. -/
instance instDecidableRelPartialCirculantGraphAdj (s k n : ℕ) :
    DecidableRel (partialCirculantGraph s k n).Adj := fun _ _ ↦
  decidable_of_iff' _ (partialCirculantGraph_adj s k n)

private lemma mod_sub_complement {a b s : ℕ} (ha : a < s) (hb : b < s) (hab : a ≠ b) :
    1 ≤ (b + s - a) % s ∧ (b + s - a) % s < s ∧
      (a + s - b) % s = s - (b + s - a) % s ∧
      (a + (b + s - a) % s) % s = b := by
  by_cases hlt : a < b
  · have h1 : b + s - a = s + (b - a) := by omega
    have h2 : a + s - b = s - (b - a) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), h2, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · have hgt : b < a := by omega
    have h1 : b + s - a = s - (a - b) := by omega
    have h2 : a + s - b = s + (a - b) := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega), h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [show a + (s - (a - b)) = s + b by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb]

private lemma mod_add_inverse {a x s : ℕ} (ha : a < s) (hx1 : 1 ≤ x) (hxs : x < s) :
    let b := (a + x) % s
    b < s ∧ b ≠ a ∧ (b + s - a) % s = x ∧ (a + s - b) % s = s - x := by
  intro b
  by_cases hsum : a + x < s
  · have hb : b = a + x := Nat.mod_eq_of_lt hsum
    rw [hb]
    have h1 : a + x + s - a = s + x := by omega
    have h2 : a + s - (a + x) = s - x := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hxs, h2, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hsum, by omega, rfl, rfl⟩
  · have hb : b = a + x - s :=
      (congrArg (· % s) (show a + x = (a + x - s) + s by omega)).trans
        ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt (by omega)))
    rw [hb]
    have h1 : a + x - s + s - a = x := by omega
    have h2 : a + s - (a + x - s) = s + (s - x) := by omega
    rw [h1, Nat.mod_eq_of_lt hxs, h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, rfl, rfl⟩

/-- Every active vertex $i < s$ in `partialCirculantGraph s k n` has degree $2k$ when
$s \le n$ and $2k < s$. -/
theorem degree_partialCirculantGraph_of_lt {s k n : ℕ} (hsn : s ≤ n) (hks : 2 * k < s)
    {i : Fin n} (hi : i.1 < s) :
    (partialCirculantGraph s k n).degree i = 2 * k := by
  let T : Finset ℕ := Finset.Ico 1 (k + 1) ∪ Finset.Ico (s - k) s
  have hdisj : Disjoint (Finset.Ico 1 (k + 1)) (Finset.Ico (s - k) s) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1 hx2
    omega
  have hcard_T : T.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard_T]
  refine Finset.card_bij (fun j _ ↦ (j.1 + s - i.1) % s) ?_ ?_ ?_
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset, partialCirculantGraph_adj] at hj
    obtain ⟨hne, _, hjs, hmod⟩ := hj
    obtain ⟨hx1, hxs, hy_eq, _⟩ := mod_sub_complement hi hjs (Fin.val_ne_of_ne hne)
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    rcases hmod with hle | hle
    · exact Or.inl ⟨hx1, by omega⟩
    · exact Or.inr ⟨by omega, hxs⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [SimpleGraph.mem_neighborFinset, partialCirculantGraph_adj] at hj₁ hj₂
    have h1 := (mod_sub_complement hi hj₁.2.2.1 (Fin.val_ne_of_ne hj₁.1)).2.2.2
    have h2 := (mod_sub_complement hi hj₂.2.2.1 (Fin.val_ne_of_ne hj₂.1)).2.2.2
    exact Fin.ext (by rw [← h1, heq, h2])
  · intro x hx
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hx
    have hx1 : 1 ≤ x := by rcases hx with h | h <;> omega
    have hxs : x < s := by rcases hx with h | h <;> omega
    obtain ⟨hb_lt, hb_ne, hb_sub, hb_rev⟩ := mod_add_inverse hi hx1 hxs
    let j : Fin n := ⟨(i.1 + x) % s, lt_of_lt_of_le hb_lt hsn⟩
    refine ⟨j, ?_, hb_sub⟩
    rw [SimpleGraph.mem_neighborFinset, partialCirculantGraph_adj]
    refine ⟨fun heq ↦ hb_ne (Fin.val_eq_of_eq heq.symm), hi, hb_lt, ?_⟩
    rcases hx with h | h
    · exact Or.inl (by rw [hb_sub]; omega)
    · exact Or.inr (by rw [hb_rev]; omega)

/-- Every vertex $i \ge s$ in `partialCirculantGraph s k n` is isolated. -/
theorem degree_partialCirculantGraph_of_le {s k n : ℕ} {i : Fin n} (hi : s ≤ i.1) :
    (partialCirculantGraph s k n).degree i = 0 := by
  have hnf : (partialCirculantGraph s k n).neighborFinset i = ∅ := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, partialCirculantGraph_adj, Finset.notMem_empty,
      iff_false, not_and]
    intro _ his _
    omega
  rw [SimpleGraph.degree, hnf, Finset.card_empty]

/-- Exact twice-edge count of `partialCirculantGraph s k n` for $s \le n$ and $2k < s$. -/
theorem two_mul_card_edgeFinset_partialCirculantGraph {s k n : ℕ}
    (hsn : s ≤ n) (hks : 2 * k < s) :
    2 * (partialCirculantGraph s k n).edgeFinset.card = s * (2 * k) := by
  rw [← (partialCirculantGraph s k n).sum_degrees_eq_twice_card_edges]
  have h := sum_fin_twoClass hsn (fun i ↦ (partialCirculantGraph s k n).degree i) (2 * k) 0
    (fun _ hi ↦ degree_partialCirculantGraph_of_lt hsn hks hi)
    (fun _ hi ↦ degree_partialCirculantGraph_of_le hi)
  simpa using h

/-- Exact semi-induced $S_{2,1}$-copy count of `partialCirculantGraph s k n` for $s \le n$
and $2k < s$. -/
theorem s21Count_partialCirculantGraph {s k n : ℕ} (hsn : s ≤ n) (hks : 2 * k < s) :
    s21Count (partialCirculantGraph s k n) = s * phiNat n (2 * k) := by
  rw [s21Count_eq_sum_phiNat, Fintype.card_fin]
  have h := sum_fin_twoClass hsn
    (fun i ↦ phiNat n ((partialCirculantGraph s k n).degree i)) (phiNat n (2 * k)) 0
    (fun _ hi ↦ by rw [degree_partialCirculantGraph_of_lt hsn hks hi])
    (fun _ hi ↦ by rw [degree_partialCirculantGraph_of_le hi, phiNat_apply]; simp)
  simpa using h

private lemma partialCirculant_lower_bound {s k : ℕ → ℕ} {σ d : ℝ}
    (hs_le : ∀ᶠ n : ℕ in atTop, s n ≤ n)
    (hks : ∀ᶠ n : ℕ in atTop, 2 * k n < s n)
    (hs_lim : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 σ))
    (hk_lim : Tendsto (fun n : ℕ ↦ ((2 * k n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 d)) :
    σ * (d ^ 2 * (1 - d)) ≤ upperProfile (σ * d) := by
  let G : ∀ n : ℕ, SimpleGraph (Fin n) := fun n ↦ partialCirculantGraph (s n) (k n) n
  have hGβ :
      Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (σ * d)) := by
    refine (hs_lim.mul hk_lim).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hs_le, hks] with n hn hsn hksn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    have hnat := two_mul_card_edgeFinset_partialCirculantGraph hsn hksn
    have hcast : 2 * ((G n).edgeFinset.card : ℝ) = (s n : ℝ) * ((2 * k n : ℕ) : ℝ) := by
      simpa [G, Nat.cast_mul] using congrArg (fun m : ℕ ↦ (m : ℝ)) hnat
    rw [hcast]
    field_simp
  have hGL : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 (σ * (d ^ 2 * (1 - d)))) := by
    have hk_le_n : ∀ᶠ n : ℕ in atTop, 2 * k n ≤ n := by
      filter_upwards [hs_le, hks] with n hsn hksn; omega
    have hphi := tendsto_phiNat_div_cube_eventually hk_le_n hk_lim
    refine (hs_lim.mul hphi).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hs_le, hks] with n hn hsn hksn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    rw [s21Density_eq_div, Fintype.card_fin]
    have hnat := s21Count_partialCirculantGraph hsn hksn
    have hcast : (s21Count (G n) : ℝ) = (s n : ℝ) * (phiNat n (2 * k n) : ℝ) := by
      simpa [G, Nat.cast_mul] using congrArg (fun m : ℕ ↦ (m : ℝ)) hnat
    rw [hcast]
    field_simp
  exact le_upperProfile_of_two_mul_div_sq G hGβ hGL

/-- Lower bound $\beta / 4 \le I(S_{2,1}, \beta)$ for $\beta \in [1/4, 1/2]$ via the
partial circulant construction. -/
theorem div_four_le_upperProfile {β : ℝ} (hβ : β ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    β / 4 ≤ upperProfile β := by
  let s : ℕ → ℕ := fun n ↦ min n (Nat.floor (2 * β * (n : ℝ)))
  let k : ℕ → ℕ := fun n ↦ min ((s n - 1) / 2) (Nat.floor ((1 / 4 : ℝ) * (n : ℝ)))
  have hs_le : ∀ᶠ n : ℕ in atTop, s n ≤ n :=
    Filter.Eventually.of_forall fun n ↦ min_le_left _ _
  have hs_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ s n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h2β : ((1 : ℕ) : ℝ) ≤ 2 * β * (n : ℝ) := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      norm_num
      nlinarith [hβ.1]
    exact le_min (by omega) (Nat.le_floor h2β)
  have hks : ∀ᶠ n : ℕ in atTop, 2 * k n < s n := by
    filter_upwards [hs_ge1] with n hsn
    have hk_le : k n ≤ (s n - 1) / 2 := min_le_left _ _
    omega
  have hfl_lim : Tendsto (fun n : ℕ ↦ ((Nat.floor (2 * β * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (2 * β)) :=
    tendsto_floor_mul_div_nat (by linarith [hβ.1])
  have hs_lim : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 (2 * β)) := by
    have hmin := tendsto_nat_div_self.min hfl_lim
    rw [min_eq_right (by linarith [hβ.2])] at hmin
    refine hmin.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [s, Nat.cast_min]
    exact min_div_div_right hn_pos.le _ _
  have hs2_lim : Tendsto (fun n : ℕ ↦ ((2 * ((s n - 1) / 2) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (2 * β)) :=
    tendsto_nat_div_of_sub_le 2 hs_lim fun _ ↦ ⟨by omega, by omega⟩
  have hq_lim : Tendsto (fun n : ℕ ↦ ((2 * Nat.floor ((1 / 4 : ℝ) * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / 2)) := by
    simpa only [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using
      tendsto_two_mul_floor_div_nat (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hk_lim : Tendsto (fun n : ℕ ↦ ((2 * k n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    have hmin := hs2_lim.min hq_lim
    rw [min_eq_right (by linarith [hβ.1])] at hmin
    refine hmin.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_eq : 2 * k n = min (2 * ((s n - 1) / 2)) (2 * Nat.floor ((1 / 4 : ℝ) * (n : ℝ))) := by
      dsimp only [k]; omega
    rw [hk_eq, Nat.cast_min]
    exact min_div_div_right hn_pos.le _ _
  have hbd := partialCirculant_lower_bound hs_le hks hs_lim hk_lim
  have h1 : (2 * β) * (1 / 2) = β := by ring
  have h2 : (2 * β) * ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2)) = β / 4 := by ring
  rwa [h1, h2] at hbd

/-- Lower bound $\beta^2 (1 - \beta) \le I(S_{2,1}, \beta)$ for $\beta \in [1/2, 1]$ via the
circulant construction. -/
theorem psi_le_upperProfile {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) :
    β ^ 2 * (1 - β) ≤ upperProfile β := by
  let s : ℕ → ℕ := fun n ↦ n
  let k : ℕ → ℕ := fun n ↦ min ((n - 1) / 2) (Nat.floor ((β / 2) * (n : ℝ)))
  have hs_le : ∀ᶠ n : ℕ in atTop, s n ≤ n := Filter.Eventually.of_forall fun _ ↦ le_rfl
  have hks : ∀ᶠ n : ℕ in atTop, 2 * k n < s n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hk_le : k n ≤ (n - 1) / 2 := min_le_left _ _
    dsimp only [s]; omega
  have hs_lim : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 1) := tendsto_nat_div_self
  have hs2_lim : Tendsto (fun n : ℕ ↦ ((2 * ((n - 1) / 2) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    tendsto_nat_div_of_sub_le 2 hs_lim fun _ ↦ by dsimp only [s]; exact ⟨by omega, by omega⟩
  have hq_lim : Tendsto (fun n : ℕ ↦ ((2 * Nat.floor ((β / 2) * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 β) := by
    simpa only [show 2 * (β / 2) = β by ring] using
      tendsto_two_mul_floor_div_nat (q := β / 2) (by linarith [hβ.1])
  have hk_lim : Tendsto (fun n : ℕ ↦ ((2 * k n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 β) := by
    have hmin := hs2_lim.min hq_lim
    rw [min_eq_right hβ.2] at hmin
    refine hmin.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_eq : 2 * k n = min (2 * ((n - 1) / 2)) (2 * Nat.floor ((β / 2) * (n : ℝ))) := by
      dsimp only [k]; omega
    rw [hk_eq, Nat.cast_min]
    exact min_div_div_right hn_pos.le _ _
  have hbd := partialCirculant_lower_bound hs_le hks hs_lim hk_lim
  simpa only [one_mul] using hbd

/-- **Theorem 1.1**: exact dense upper profile
$I(S_{2,1}, \beta)$ for $\beta \in [1/4, 1]$. -/
theorem upper_profile_dense :
    ∀ β ∈ Set.Icc (1 / 4 : ℝ) 1,
      upperProfile β = if β ≤ 1 / 2 then β / 4 else β ^ 2 * (1 - β) := by
  intro β hβ
  split_ifs with hle
  · exact le_antisymm (upperProfile_le_div_four ⟨by linarith [hβ.1], hβ.2⟩)
      (div_four_le_upperProfile ⟨hβ.1, hle⟩)
  · have hge : 1 / 2 ≤ β := le_of_not_ge hle
    exact le_antisymm (upperProfile_le_psi ⟨hge, hβ.2⟩) (psi_le_upperProfile ⟨hge, hβ.2⟩)

/-! ### 4. Full Upper Profile and Confirmation of Conjecture 1.3 -/

/-- Full four-branch upper fixed-density profile for $S_{2,1}$ on $[0, 1]$, combining
Theorems 1.1 and 1.4. -/
theorem upper_profile_full :
    ∀ β ∈ Set.Icc (0 : ℝ) 1,
      upperProfile β =
        if β ≤ betaStar then splitProfile β
        else if β ≤ 1 / 4 then quasiCliqueProfile β
        else if β ≤ 1 / 2 then β / 4
        else β ^ 2 * (1 - β) := by
  intro β hβ
  by_cases hlow : β ≤ 1 / 4
  · rw [upper_profile_low_density β ⟨hβ.1, hlow⟩]
    split_ifs with h1 <;> [rfl; rfl]
  · have hge : 1 / 4 ≤ β := le_of_not_ge hlow
    have hnot_star : ¬ β ≤ betaStar := not_le.mpr (lt_of_lt_of_le betaStar_lt_one_fourth hge)
    rw [upper_profile_dense β ⟨hge, hβ.2⟩]
    simp only [hnot_star, ↓reduceIte, hlow]

/-- Conjecture 1.3: there exists $y \in (0, 1/4)$ such that
$I(S_{2,1}, \beta)$ agrees with the four-branch piecewise formula on $[0, 1]$. -/
def blmpvUpperConjecture : Prop :=
  ∃ y ∈ Set.Ioo (0 : ℝ) (1 / 4),
    ∀ β ∈ Set.Icc (0 : ℝ) 1,
      upperProfile β =
        if β ≤ y then splitProfile β
        else if β ≤ 1 / 4 then β ^ (3 / 2 : ℝ) * (1 - √β)
        else if β ≤ 1 / 2 then β / 4
        else β ^ 2 * (1 - β)

theorem blmpvUpperConjecture_def :
    blmpvUpperConjecture =
      (∃ y ∈ Set.Ioo (0 : ℝ) (1 / 4),
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          upperProfile β =
            if β ≤ y then splitProfile β
            else if β ≤ 1 / 4 then β ^ (3 / 2 : ℝ) * (1 - √β)
            else if β ≤ 1 / 2 then β / 4
            else β ^ 2 * (1 - β)) := by
  rfl

/-- Confirmation of Conjecture 1.3, witnessed by
$y = \beta_* = t_*^2 \in (0, 1/4)$. -/
theorem blmpvUpperConjecture_true : blmpvUpperConjecture := by
  refine ⟨betaStar, betaStar_mem_Ioo, fun β hβ ↦ ?_⟩
  rw [upper_profile_full β hβ]
  split_ifs with h1 h2
  · rfl
  · rw [quasiCliqueProfile_eq_rpow hβ.1]
  · rfl
  · rfl

end Papers.arxiv_2606_23351

end
