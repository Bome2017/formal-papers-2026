module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "On Constructive
   Connectedness Properties", arXiv:2606.08455 (v1, June 2026),
   https://arxiv.org/abs/2606.08455. Original paper copyright (c) 2026 Douglas S. Bridges,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2606_08455.HalfLineBounds

import Mathlib.Topology.Order.IntermediateValue

/-!
# Characterizations of C-Connected and O-Connected Subsets of `ℝ`

This module formalizes Theorems 1 and 2 ( and ) from Douglas S.
Bridges, *On Constructive Connectedness Properties* (`arXiv:2606.08455v1`), Subsection *Types of
connectedness*:

1. **Characterization of C-connected subsets of `ℝ`**: formalizing both
   directions directly (using Lemmas  and  forward, and the
   explicit $3/4$-ratio nested-interval bisection argument backward), we prove that `S ⊆ ℝ` is
   C-connected if and only if `[a, b] ⊆ S` whenever `a, b ∈ S` and `a < b`.
2. **Characterization of O-connected subsets of `ℝ`**: formalizing both
   directions directly (via open left half-lines `S ∩ (-∞, x)` forward, and nested bisection plus
   subspace openness backward), we prove that `S ⊆ ℝ` is O-connected if and only if `(a, b) ⊆ S`
   whenever `a, b ∈ S` and `a < b`.

Under standard Lean axioms, conditional completeness of `ℝ` makes every nonempty subset located
(`Metric.isLocated_iff_nonempty`), so the main results hold without redundant `IsLocated S`
hypotheses on `S : Set ℝ`, strictly generalizing the constructive statements.

## Main declarations

- `Papers.arxiv_2606_08455.IsCConnected.Icc_subset_direct`,
  `Papers.arxiv_2606_08455.isCConnected_of_forall_Icc_subset`,
  `Papers.arxiv_2606_08455.isCConnected_real_iff_forall_Icc_subset`,
  `Papers.arxiv_2606_08455.isCConnected_real_iff_forall_le_Icc_subset`,
  `Papers.arxiv_2606_08455.isCConnected_real_iff_isPreconnected`:
  Theorem 1 and direct constructive-style proofs of both directions.
- `Papers.arxiv_2606_08455.IsOConnected.Ioo_subset_direct`,
  `Papers.arxiv_2606_08455.isOConnected_of_forall_Ioo_subset`,
  `Papers.arxiv_2606_08455.isOConnected_real_iff_forall_Ioo_subset`,
  `Papers.arxiv_2606_08455.isOConnected_real_iff_isCConnected`,
  `Papers.arxiv_2606_08455.isOConnected_real_iff_isPreconnected`,
  `Papers.arxiv_2606_08455.isCConnected_Ioo`, `Papers.arxiv_2606_08455.isDConnected_Ioo`,
  `Papers.arxiv_2606_08455.isOConnected_Ioo`,
  `Papers.arxiv_2606_08455.isConstructiveConnected_Ioo`,
  `Papers.arxiv_2606_08455.not_isOConnected_punctured_zero`:
  Theorem 2, equivalence with C-connectedness on `ℝ`, and concrete open-interval
  and punctured-line witnesses.

## Source correspondence

- `On_constructive_connectedness_properties.tex`
  (`arXiv:2606.08455v1`), `\subsection{Types of connectedness}`:
  -  (Theorem 1, ll. 207–274): `IsCConnected.Icc_subset_direct`,
    `isCConnected_of_forall_Icc_subset`, `isCConnected_real_iff_forall_Icc_subset`.
  -  (Theorem 2, ll. 293–328): `IsOConnected.Ioo_subset_direct`,
    `isOConnected_of_forall_Ioo_subset`, `isOConnected_real_iff_forall_Ioo_subset`.

## Formalization Notes

- Theorem  proof (l. 322) writes `(x - r, x + r) ⊂ A` instead of the
  subspace-relative inclusion `(x - r, x + r) ∩ S ⊆ A` (see `README.md#formalization-notes`).
- Minor variable slips at l. 228 (`x ∈ A` for `s ∈ A`) and l. 326 (`\alpha` for `a`).
-/

public section

namespace Papers.arxiv_2606_08455

open Filter Metric Set
open scoped Topology

/-! ### Theorem 1: Characterization of C-Connected Subsets of `ℝ` -/

section CConnectedReal

/-- Direct forward implication of **Theorem 1**: if `S ⊆ ℝ` is C-connected
and `a, b ∈ S` with `a < b`, then `[a, b] ⊆ S`, proved via Lemmas  and
 and closed half-line cuts. -/
theorem IsCConnected.Icc_subset_direct {S : Set ℝ} (hSC : IsCConnected S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : Set.Icc a b ⊆ S := by
  intro x hx
  have hdense : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b) :=
    hSC.isDConnected.Icc_subset_closure_inter ha hb
  by_cases hxb : x < b
  · let A : Set ↥S := (Subtype.val : ↥S → ℝ) ⁻¹' Set.Iic x
    have hA_img : (Subtype.val : ↥S → ℝ) '' A = S ∩ Set.Iic x := by
      ext y
      exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ ⟨u.2, hu⟩, fun hy ↦ ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
    have hAloc : IsLocated A :=
      isLocated_subtype_iff_image.mpr (hA_img ▸ isLocated_inter_Iic_of_dense_Icc ha hab hdense hx)
    have hAc : IsClosed A := isClosed_preimage_val isClosed_Iic
    have hmc : (metricCompl A).Nonempty := by
      refine ⟨⟨b, hb⟩, mem_metricCompl_subtype_of_le_dist (sub_pos.mpr hxb) fun y hy ↦ ?_⟩
      have hy_le : (y : ℝ) ≤ x := mem_preimage.mp hy
      change b - x ≤ dist b (y : ℝ)
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    obtain ⟨ξ, hξA, hξcl⟩ := isCConnected_iff.mp hSC A hAloc hAc hmc
    have hξ_le : (ξ : ℝ) ≤ x := mem_preimage.mp hξA
    have hx_le : x ≤ (ξ : ℝ) := by
      by_contra hxlt
      have hξlt : (ξ : ℝ) < x := lt_of_not_ge hxlt
      rw [Metric.mem_closure_iff] at hξcl
      obtain ⟨s, hs_mc, hdist⟩ := hξcl (x - (ξ : ℝ)) (sub_pos.mpr hξlt)
      have hs_dist : dist (ξ : ℝ) (s : ℝ) < x - (ξ : ℝ) := by
        simpa [Subtype.dist_eq] using hdist
      rw [Real.dist_eq, abs_lt] at hs_dist
      have hsA : s ∈ A := mem_preimage.mpr (mem_Iic.mpr (by linarith [hs_dist.1]))
      exact notMem_of_mem_metricCompl hs_mc hsA
    exact le_antisymm hξ_le hx_le ▸ ξ.2
  · have hbx : x = b := le_antisymm hx.2 (le_of_not_gt hxb)
    exact hbx ▸ hb

private structure BisectionState {S : Set ℝ} (A : Set ↥S) (u₀ v₀ : ↥S) : Type where
  left : ↥S
  right : ↥S
  left_ge : (u₀ : ℝ) ≤ (left : ℝ)
  lt : (left : ℝ) < (right : ℝ)
  right_le : (right : ℝ) ≤ (v₀ : ℝ)
  either_side : (left ∈ A ∧ right ∈ metricCompl A) ∨ (left ∈ metricCompl A ∧ right ∈ A)

private theorem exists_bisectStep {S : Set ℝ} {A : Set ↥S} {u₀ v₀ : ↥S}
    (hIcc : Set.Icc (u₀ : ℝ) (v₀ : ℝ) ⊆ S) (hAloc : IsLocated A)
    (s : BisectionState A u₀ v₀) :
    ∃ t : BisectionState A u₀ v₀,
      (s.left : ℝ) ≤ (t.left : ℝ) ∧ (t.right : ℝ) ≤ (s.right : ℝ) ∧
        (t.right : ℝ) - (t.left : ℝ) ≤ (3 / 4 : ℝ) * ((s.right : ℝ) - (s.left : ℝ)) := by
  classical
  set c_real : ℝ := ((s.left : ℝ) + (s.right : ℝ)) / 2
  have hc_mem : c_real ∈ Set.Icc (u₀ : ℝ) (v₀ : ℝ) := by
    dsimp only [c_real]
    exact ⟨by linarith [s.left_ge, s.lt], by linarith [s.right_le, s.lt]⟩
  let c : ↥S := ⟨c_real, hIcc hc_mem⟩
  rcases lt_or_ge 0 (infDist c A) with hc_pos | hc_nonpos
  · have hc_mc : c ∈ metricCompl A := hAloc.mem_metricCompl_iff_infDist_pos.mpr hc_pos
    rcases s.either_side with ⟨hlA, _⟩ | ⟨_, hrA⟩
    · refine ⟨⟨s.left, c, s.left_ge, ?_, ?_, Or.inl ⟨hlA, hc_mc⟩⟩, le_rfl, ?_, ?_⟩
      · change (s.left : ℝ) < c_real; dsimp only [c_real]; linarith [s.lt]
      · change c_real ≤ (v₀ : ℝ); dsimp only [c_real]; linarith [s.right_le, s.lt]
      · change c_real ≤ (s.right : ℝ); dsimp only [c_real]; linarith [s.lt]
      · change c_real - (s.left : ℝ) ≤ (3 / 4 : ℝ) * ((s.right : ℝ) - (s.left : ℝ))
        dsimp only [c_real]; linarith [s.lt]
    · refine ⟨⟨c, s.right, ?_, ?_, s.right_le, Or.inr ⟨hc_mc, hrA⟩⟩, ?_, le_rfl, ?_⟩
      · change (u₀ : ℝ) ≤ c_real; dsimp only [c_real]; linarith [s.left_ge, s.lt]
      · change c_real < (s.right : ℝ); dsimp only [c_real]; linarith [s.lt]
      · change (s.left : ℝ) ≤ c_real; dsimp only [c_real]; linarith [s.lt]
      · change (s.right : ℝ) - c_real ≤ (3 / 4 : ℝ) * ((s.right : ℝ) - (s.left : ℝ))
        dsimp only [c_real]; linarith [s.lt]
  · have hc_lt : infDist c A < ((s.right : ℝ) - (s.left : ℝ)) / 4 :=
      hc_nonpos.trans_lt (by linarith [s.lt])
    have h_ex : ∃ a' ∈ A, dist c a' < ((s.right : ℝ) - (s.left : ℝ)) / 4 :=
      (infDist_lt_iff hAloc.nonempty).mp hc_lt
    let a' : ↥S := h_ex.choose
    have ha'A : a' ∈ A := h_ex.choose_spec.1
    have ha'dist : dist a' c < ((s.right : ℝ) - (s.left : ℝ)) / 4 :=
      dist_comm c a' ▸ h_ex.choose_spec.2
    have ha'real : |(a' : ℝ) - c_real| < ((s.right : ℝ) - (s.left : ℝ)) / 4 := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using ha'dist
    rw [abs_lt] at ha'real
    rcases s.either_side with ⟨_, hrmc⟩ | ⟨hlmc, _⟩
    · refine ⟨⟨a', s.right, ?_, ?_, s.right_le, Or.inl ⟨ha'A, hrmc⟩⟩, ?_, le_rfl, ?_⟩
      · dsimp only [c_real] at ha'real; linarith [s.left_ge, s.lt]
      · dsimp only [c_real] at ha'real; linarith [s.lt]
      · dsimp only [c_real] at ha'real; linarith [s.lt]
      · dsimp only [c_real] at ha'real; linarith [s.lt]
    · refine ⟨⟨s.left, a', s.left_ge, ?_, ?_, Or.inr ⟨hlmc, ha'A⟩⟩, le_rfl, ?_, ?_⟩
      · dsimp only [c_real] at ha'real; linarith [s.lt]
      · dsimp only [c_real] at ha'real; linarith [s.right_le, s.lt]
      · dsimp only [c_real] at ha'real; linarith [s.lt]
      · dsimp only [c_real] at ha'real; linarith [s.lt]

private theorem exists_mem_closure_inter_metricCompl_oriented {S : Set ℝ}
    (hIcc_sub : ∀ {u₀ v₀ : ↥S}, (u₀ : ℝ) < (v₀ : ℝ) → Set.Icc (u₀ : ℝ) (v₀ : ℝ) ⊆ S)
    {A : Set ↥S} (hAloc : IsLocated A) {u₀ v₀ : ↥S} (huv₀ : (u₀ : ℝ) < (v₀ : ℝ))
    (s₀ : BisectionState A u₀ v₀) :
    ∃ ξ : ↥S, (ξ : ℝ) ∈ Set.Icc (u₀ : ℝ) (v₀ : ℝ) ∧
      ξ ∈ closure A ∧ ξ ∈ closure (metricCompl A) := by
  classical
  have hIcc : Set.Icc (u₀ : ℝ) (v₀ : ℝ) ⊆ S := hIcc_sub huv₀
  let seq : ℕ → BisectionState A u₀ v₀ :=
    Nat.rec s₀ fun _ prev ↦ (exists_bisectStep hIcc hAloc prev).choose
  have hrel : ∀ n : ℕ,
      ((seq n).left : ℝ) ≤ ((seq (n + 1)).left : ℝ) ∧
      ((seq (n + 1)).right : ℝ) ≤ ((seq n).right : ℝ) ∧
      ((seq (n + 1)).right : ℝ) - ((seq (n + 1)).left : ℝ) ≤
        (3 / 4 : ℝ) * (((seq n).right : ℝ) - ((seq n).left : ℝ)) :=
    fun n ↦ (exists_bisectStep hIcc hAloc (seq n)).choose_spec
  let u : ℕ → ℝ := fun n ↦ ((seq n).left : ℝ)
  let v : ℕ → ℝ := fun n ↦ ((seq n).right : ℝ)
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun n ↦ (hrel n).1
  have huv_lt : ∀ n, u n < v n := fun n ↦ (seq n).lt
  have hu_bdd : BddAbove (Set.range u) :=
    ⟨(v₀ : ℝ), by rintro _ ⟨n, rfl⟩; exact (huv_lt n).le.trans (seq n).right_le⟩
  let ξ_real : ℝ := iSup u
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 ξ_real) :=
    tendsto_atTop_ciSup hu_mono hu_bdd
  have hv_sub_u : ∀ n, v n - u n ≤ (3 / 4 : ℝ) ^ n * (v 0 - u 0) := by
    intro n
    induction n with
    | zero => simp [u, v]
    | succ n ih =>
      calc
        v (n + 1) - u (n + 1) ≤ (3 / 4 : ℝ) * (v n - u n) := (hrel n).2.2
        _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ n * (v 0 - u 0)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 4 : ℝ) ^ (n + 1) * (v 0 - u 0) := by ring
  have hdiff_tendsto : Filter.Tendsto (fun n ↦ v n - u n) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ sub_nonneg.mpr (huv_lt n).le) hv_sub_u
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_const (v 0 - u 0)
  have hv_tendsto : Filter.Tendsto v Filter.atTop (𝓝 ξ_real) := by
    have heq : v = fun n ↦ u n + (v n - u n) := funext fun n ↦ by ring
    rw [heq]
    simpa only [add_zero] using hu_tendsto.add hdiff_tendsto
  have hξ_mem_Icc : ξ_real ∈ Set.Icc (u₀ : ℝ) (v₀ : ℝ) :=
    ⟨(seq 0).left_ge.trans (le_ciSup hu_bdd 0),
      ciSup_le fun n ↦ (huv_lt n).le.trans (seq n).right_le⟩
  let ξ : ↥S := ⟨ξ_real, hIcc hξ_mem_Icc⟩
  let a_seq : ℕ → ↥S := fun n ↦ if (seq n).left ∈ A then (seq n).left else (seq n).right
  let b_seq : ℕ → ↥S := fun n ↦ if (seq n).left ∈ A then (seq n).right else (seq n).left
  have ha_mem : ∀ n, a_seq n ∈ A := fun n ↦ by
    dsimp only [a_seq]
    split_ifs with h
    · exact h
    · rcases (seq n).either_side with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact (h hl).elim
      · exact hr
  have hb_mem : ∀ n, b_seq n ∈ metricCompl A := fun n ↦ by
    dsimp only [b_seq]
    split_ifs with h
    · rcases (seq n).either_side with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact hr
      · exact (notMem_of_mem_metricCompl hl h).elim
    · rcases (seq n).either_side with ⟨hl, _⟩ | ⟨hl, _⟩
      · exact (h hl).elim
      · exact hl
  have ha_real_tendsto : Filter.Tendsto (fun n ↦ (a_seq n : ℝ)) Filter.atTop (𝓝 ξ_real) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu_tendsto hv_tendsto ?_ ?_
    · intro n; dsimp only [a_seq, u]; split_ifs <;> [exact le_rfl; exact (huv_lt n).le]
    · intro n; dsimp only [a_seq, v]; split_ifs <;> [exact (huv_lt n).le; exact le_rfl]
  have hb_real_tendsto : Filter.Tendsto (fun n ↦ (b_seq n : ℝ)) Filter.atTop (𝓝 ξ_real) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu_tendsto hv_tendsto ?_ ?_
    · intro n; dsimp only [b_seq, u]; split_ifs <;> [exact (huv_lt n).le; exact le_rfl]
    · intro n; dsimp only [b_seq, v]; split_ifs <;> [exact le_rfl; exact (huv_lt n).le]
  have ha_tendsto : Filter.Tendsto a_seq Filter.atTop (𝓝 ξ) :=
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr ha_real_tendsto
  have hb_tendsto : Filter.Tendsto b_seq Filter.atTop (𝓝 ξ) :=
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr hb_real_tendsto
  exact ⟨ξ, hξ_mem_Icc,
    mem_closure_of_tendsto ha_tendsto (Filter.Eventually.of_forall ha_mem),
    mem_closure_of_tendsto hb_tendsto (Filter.Eventually.of_forall hb_mem)⟩

private theorem exists_mem_closure_inter_metricCompl_real {S : Set ℝ}
    (hIcc : ∀ a ∈ S, ∀ b ∈ S, a < b → Set.Icc a b ⊆ S)
    {A : Set ↥S} (hAloc : IsLocated A) {a b : ↥S} (ha : a ∈ A) (hb : b ∈ metricCompl A) :
    ∃ ξ : ↥S, (ξ : ℝ) ∈ Set.Icc (min (a : ℝ) (b : ℝ)) (max (a : ℝ) (b : ℝ)) ∧
      ξ ∈ closure A ∧ ξ ∈ closure (metricCompl A) := by
  have hne : (a : ℝ) ≠ (b : ℝ) := fun h ↦
    notMem_of_mem_metricCompl (Subtype.ext h ▸ hb) ha
  have hIcc_sub : ∀ {u₀ v₀ : ↥S}, (u₀ : ℝ) < (v₀ : ℝ) → Set.Icc (u₀ : ℝ) (v₀ : ℝ) ⊆ S :=
    fun {u₀ v₀} huv ↦ hIcc u₀.1 u₀.2 v₀.1 v₀.2 huv
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [min_eq_left hab.le, max_eq_right hab.le]
    exact exists_mem_closure_inter_metricCompl_oriented hIcc_sub hAloc hab
      ⟨a, b, le_rfl, hab, le_rfl, Or.inl ⟨ha, hb⟩⟩
  · rw [min_eq_right hba.le, max_eq_left hba.le]
    exact exists_mem_closure_inter_metricCompl_oriented hIcc_sub hAloc hba
      ⟨b, a, le_rfl, hba, le_rfl, Or.inr ⟨hb, ha⟩⟩

/-- Direct backward implication of **Theorem 1**: if `S ⊆ ℝ` contains `[a, b]`
whenever `a, b ∈ S` and `a < b`, then `S` is C-connected, proved via the explicit nested-interval
bisection argument. -/
theorem isCConnected_of_forall_Icc_subset {S : Set ℝ}
    (hIcc : ∀ a ∈ S, ∀ b ∈ S, a < b → Set.Icc a b ⊆ S) : IsCConnected S := by
  rw [isCConnected_iff]
  intro A hAloc hAc ⟨b, hb⟩
  obtain ⟨a, ha⟩ := hAloc.nonempty
  obtain ⟨ξ, _, hξclA, hξclmc⟩ := exists_mem_closure_inter_metricCompl_real hIcc hAloc ha hb
  exact ⟨ξ, hAc.closure_eq ▸ hξclA, hξclmc⟩

/-- **Theorem 1**: a subset `S ⊆ ℝ` is C-connected if and only if `[a, b] ⊆ S`
whenever `a, b ∈ S` and `a < b`. -/
theorem isCConnected_real_iff_forall_Icc_subset {S : Set ℝ} :
    IsCConnected S ↔ ∀ a ∈ S, ∀ b ∈ S, a < b → Set.Icc a b ⊆ S :=
  ⟨fun hSC _ ha _ hb hab ↦ hSC.Icc_subset_direct ha hb hab, isCConnected_of_forall_Icc_subset⟩

/-- Non-strict interval endpoint form of Theorem . -/
theorem isCConnected_real_iff_forall_le_Icc_subset {S : Set ℝ} :
    IsCConnected S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≤ b → Set.Icc a b ⊆ S := by
  rw [isCConnected_real_iff_forall_Icc_subset]
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ h a ha b hb hab.le⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa only [Set.Icc_self, singleton_subset_iff] using ha
  · exact h a ha b hb hlt

/-- Equivalence between `IsCConnected S` and `IsPreconnected S` on `ℝ`. -/
theorem isCConnected_real_iff_isPreconnected {S : Set ℝ} :
    IsCConnected S ↔ IsPreconnected S :=
  isCConnected_iff_preconnectedSpace.trans isPreconnected_iff_preconnectedSpace.symm

end CConnectedReal

/-! ### Theorem 2: Characterization of O-Connected Subsets of `ℝ` -/

section OConnectedReal

/-- Direct forward implication of **Theorem 2**: if `S ⊆ ℝ` is O-connected
and `a, b ∈ S` with `a < b`, then `(a, b) ⊆ S`. -/
theorem IsOConnected.Ioo_subset_direct {S : Set ℝ} (hSO : IsOConnected S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : Set.Ioo a b ⊆ S := by
  intro x hx
  have hdense : Set.Icc a b ⊆ closure (S ∩ Set.Icc a b) :=
    hSO.isDConnected.Icc_subset_closure_inter ha hb
  have hx_Icc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
  let A : Set ↥S := (Subtype.val : ↥S → ℝ) ⁻¹' Set.Iio x
  have hA_img : (Subtype.val : ↥S → ℝ) '' A = S ∩ Set.Iio x := by
    ext y
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ ⟨u.2, hu⟩, fun hy ↦ ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
  have hltb : IsLocallyTotallyBounded (S ∩ Set.Iio x) :=
    (isLocallyTotallyBounded_inter_Iic_of_dense_Icc ha hab hdense hx_Icc).subset
      (inter_subset_inter_right S Iio_subset_Iic_self)
  have hAloc : IsLocated A :=
    isLocated_subtype_iff_image.mpr (hA_img ▸ hltb.isLocated ⟨a, ha, hx.1⟩)
  have hAo : IsOpen A := isOpen_preimage_val isOpen_Iio
  have hmc : (metricCompl A).Nonempty := by
    refine ⟨⟨b, hb⟩, mem_metricCompl_subtype_of_le_dist (sub_pos.mpr hx.2) fun y hy ↦ ?_⟩
    have hy_lt : (y : ℝ) < x := mem_preimage.mp hy
    rw [Real.dist_eq]
    have hby : (y : ℝ) < b := hy_lt.trans hx.2
    change b - x ≤ |b - (y : ℝ)|
    rw [abs_of_pos (sub_pos.mpr hby)]
    linarith
  obtain ⟨ξ, hξcl, hξne⟩ := isOConnected_iff.mp hSO A hAloc hAo hmc
  have hcl_sub : closure A ⊆ (Subtype.val : ↥S → ℝ) ⁻¹' Set.Iic x :=
    (isClosed_preimage_val isClosed_Iic).closure_subset_iff.mpr
      (preimage_mono Iio_subset_Iic_self)
  have hξ_le : (ξ : ℝ) ≤ x := hcl_sub hξcl
  have hx_le : x ≤ (ξ : ℝ) := by
    by_contra hxlt
    have hξA : ξ ∈ A := mem_preimage.mpr (lt_of_not_ge hxlt)
    exact (hξne ξ hξA).ne' (dist_self ξ)
  exact le_antisymm hξ_le hx_le ▸ ξ.2

/-- Direct backward implication of **Theorem 2**: if `S ⊆ ℝ` contains `(a, b)`
whenever `a, b ∈ S` and `a < b`, then `S` is O-connected, proved via nested-interval bisection and
subspace openness `(x - r, x + r) ∩ S ⊆ A`. -/
theorem isOConnected_of_forall_Ioo_subset {S : Set ℝ}
    (hIoo : ∀ a ∈ S, ∀ b ∈ S, a < b → Set.Ioo a b ⊆ S) : IsOConnected S := by
  have hIcc : ∀ a ∈ S, ∀ b ∈ S, a < b → Set.Icc a b ⊆ S := by
    intro a ha b hb hab z hz
    rcases eq_or_lt_of_le hz.1 with rfl | haz
    · exact ha
    · rcases eq_or_lt_of_le hz.2 with rfl | hzb
      · exact hb
      · exact hIoo a ha b hb hab ⟨haz, hzb⟩
  rw [isOConnected_iff]
  intro A hAloc hAo ⟨b, hb⟩
  obtain ⟨a, ha⟩ := hAloc.nonempty
  obtain ⟨ξ, _, hξclA, hξclmc⟩ := exists_mem_closure_inter_metricCompl_real hIcc hAloc ha hb
  refine ⟨ξ, hξclA, fun x hxA ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hAo x hxA
  by_contra hnot
  have hlt_r : dist ξ x < r := (le_of_not_gt hnot).trans_lt hr_pos
  have hpos_rem : 0 < r - dist ξ x := sub_pos.mpr hlt_r
  obtain ⟨y, hy_mc, hydist⟩ := Metric.mem_closure_iff.mp hξclmc (r - dist ξ x) hpos_rem
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball]
    calc
      dist y x ≤ dist y ξ + dist ξ x := dist_triangle y ξ x
      _ = dist ξ y + dist ξ x := by rw [dist_comm]
      _ < (r - dist ξ x) + dist ξ x := add_lt_add_left hydist (dist ξ x)
      _ = r := sub_add_cancel r _
  exact notMem_of_mem_metricCompl hy_mc (hr_sub hy_ball)

/-- **Theorem 2**: a subset `S ⊆ ℝ` is O-connected if and only if `(a, b) ⊆ S`
whenever `a, b ∈ S` and `a < b`. -/
theorem isOConnected_real_iff_forall_Ioo_subset {S : Set ℝ} :
    IsOConnected S ↔ ∀ a ∈ S, ∀ b ∈ S, a < b → Set.Ioo a b ⊆ S :=
  ⟨fun hSO _ ha _ hb hab ↦ hSO.Ioo_subset_direct ha hb hab, isOConnected_of_forall_Ioo_subset⟩

/-- Equivalence between `IsOConnected S` and `IsCConnected S` on `ℝ`. -/
theorem isOConnected_real_iff_isCConnected {S : Set ℝ} :
    IsOConnected S ↔ IsCConnected S :=
  isOConnected_iff_preconnectedSpace.trans isCConnected_iff_preconnectedSpace.symm

/-- Equivalence between `IsOConnected S` and `IsPreconnected S` on `ℝ`. -/
theorem isOConnected_real_iff_isPreconnected {S : Set ℝ} :
    IsOConnected S ↔ IsPreconnected S :=
  isOConnected_iff_preconnectedSpace.trans isPreconnected_iff_preconnectedSpace.symm

/-- Every open interval `Set.Ioo a b` in `ℝ` is C-connected. -/
theorem isCConnected_Ioo (a b : ℝ) : IsCConnected (Set.Ioo a b) :=
  isCConnected_real_iff_isPreconnected.mpr isPreconnected_Ioo

/-- Every open interval `Set.Ioo a b` in `ℝ` is D-connected. -/
theorem isDConnected_Ioo (a b : ℝ) : IsDConnected (Set.Ioo a b) :=
  (isCConnected_Ioo a b).isDConnected

/-- Every open interval `Set.Ioo a b` in `ℝ` is O-connected. -/
theorem isOConnected_Ioo (a b : ℝ) : IsOConnected (Set.Ioo a b) :=
  isOConnected_real_iff_isPreconnected.mpr isPreconnected_Ioo

/-- Every open interval `Set.Ioo a b` in `ℝ` is constructively connected. -/
theorem isConstructiveConnected_Ioo (a b : ℝ) : IsConstructiveConnected (Set.Ioo a b) :=
  isConstructiveConnected_iff_preconnectedSpace.mpr
    (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo)

/-- Negative witness: the punctured real line `({0} : Set ℝ)ᶜ` is not O-connected (nor C- or
D-connected), since `-1, 1 ∈ ({0} : Set ℝ)ᶜ` while `0 ∉ ({0} : Set ℝ)ᶜ`. -/
theorem not_isOConnected_punctured_zero : ¬ IsOConnected (({0} : Set ℝ)ᶜ : Set ℝ) := by
  intro hO
  have hsub :=
    isOConnected_real_iff_forall_Ioo_subset.mp hO (-1) (by simp) 1 (by simp) (by norm_num)
  exact hsub ⟨by norm_num, by norm_num⟩ rfl

end OConnectedReal

end Papers.arxiv_2606_08455
