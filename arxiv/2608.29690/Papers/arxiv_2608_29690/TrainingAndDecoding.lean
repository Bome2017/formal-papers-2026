module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roderich Wallrath, "Transformer-Based Flow Shop
Scheduling Using MILP-Generated Training Data", arXiv:2608.29690 (v1),
https://arxiv.org/abs/2608.29690v1. Original paper copyright (c) 2026 Roderich Wallrath, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_29690.TransformerArchitecture

/-!
# Cross-Entropy Training Loss, Temperature/Nucleus Sampling, and Best-of-K Search

Formalization of the supervised next-token cross-entropy training objective, constrained-masked
temperature softmax, nucleus (`top-p`) filtering, unmodified `(T, p) = (1, 1)` recovery, and
best-of-$K_s$ makespan search from Sections 3.2 and 4 of Roderich Wallrath, *Transformer-Based
Flow Shop Scheduling Using MILP-Generated Training Data* (`arXiv:2608.29690v1`).

## Main declarations

All declarations reside in the `Papers.arxiv_2608_29690` namespace:

- **Cross-entropy next-token loss**: `crossEntropyLoss`, `crossEntropyLoss_eq_logSumExp_sub`,
  `crossEntropyLoss_nonneg`, `crossEntropyLoss_pos_of_card_gt_one`, `crossEntropyLoss_add_const`.
- **Constrained-masked temperature softmax and nucleus (`top-p`) filtering**: `tempMaskedDist`,
  `tempMaskedDist_eq_zero_of_not_mem`, `tempMaskedDist_nonneg`, `tempMaskedDist_pos_of_mem`,
  `sum_tempMaskedDist`, `isSimplexWeightOn_tempMaskedDist`, `tempMaskedDist_one_eq_nextTokenDist`,
  `log_div_tempMaskedDist_eq`, `div_tempMaskedDist_lt_of_temp_lt`,
  `tendsto_tempMaskedDist_nhdsGT_zero_eq_one`, `IsValidNucleus`, `exists_isValidNucleus`,
  `nucleusRenormDist`, `validNucleus_eq_self_of_p_eq_one`, `isValidNucleus_tempMaskedDist_one_iff`,
  `nucleusRenormDist_one_one_eq_tempMaskedDist`.
- **Best-of-$K_s$ makespan search**: `bestOfKMakespan`, `bestOfKMakespan_le_sample`,
  `bestOfKMakespan_le_greedy`, `exists_sample_eq_bestOfKMakespan`, `le_bestOfKMakespan_iff`,
  `bestOfKMakespan_mono_budget`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.29690v1`):
- Section 4: supervised next-token cross-entropy loss.
- Section 3.2: constrained masking, temperature scaling
  $T$, nucleus $p$ filtering, unmodified $(T, p) = (1, 1)$ distribution recovery, deterministic
  greedy sample `0`, and best-of-$K_s$ sampling-based makespan search.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29690

/-! ### 1. Cross-entropy next-token training loss -/

section CrossEntropy

variable {V : Type*}

/-- Supervised next-token cross-entropy loss $-\log \mathrm{softmax}_F(z)(v^\star)$. -/
noncomputable def crossEntropyLoss (F : Finset V) (z : V → ℝ) (v_star : V) : ℝ :=
  -Real.log (F.softmax z v_star)

lemma crossEntropyLoss_def (F : Finset V) (z : V → ℝ) (v_star : V) :
    crossEntropyLoss F z v_star = -Real.log (F.softmax z v_star) := rfl

/-- On any nonempty candidate set `F`, `crossEntropyLoss` equals `F.logSumExp z - z v_star`. -/
theorem crossEntropyLoss_eq_logSumExp_sub {F : Finset V} (hF : F.Nonempty)
    (z : V → ℝ) (v_star : V) : crossEntropyLoss F z v_star = F.logSumExp z - z v_star := by
  rw [crossEntropyLoss_def, F.log_softmax hF z v_star, neg_sub]

/-- Nonnegativity of `crossEntropyLoss` for every target token `v_star ∈ F`. -/
theorem crossEntropyLoss_nonneg {F : Finset V} (z : V → ℝ) {v_star : V} (hv : v_star ∈ F) :
    0 ≤ crossEntropyLoss F z v_star := by
  rw [crossEntropyLoss_eq_logSumExp_sub ⟨v_star, hv⟩, sub_nonneg]; exact F.le_logSumExp z hv

/-- Strict positivity of `crossEntropyLoss` whenever `v_star ∈ F` and `1 < F.card`. -/
theorem crossEntropyLoss_pos_of_card_gt_one {F : Finset V} (z : V → ℝ)
    {v_star : V} (hv : v_star ∈ F) (hcard : 1 < F.card) : 0 < crossEntropyLoss F z v_star := by
  classical
  have hF : F.Nonempty := ⟨v_star, hv⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ F, u ≠ v_star :=
    if hav : a = v_star then ⟨b, hb, hav ▸ hab.symm⟩ else ⟨a, ha, hav⟩
  have hpair_sub : ({v_star, u} : Finset V) ⊆ F :=
    Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hu⟩
  have hsum_le : F.softmax z v_star + F.softmax z u ≤ ∑ w ∈ F, F.softmax z w := by
    rw [← Finset.sum_pair hne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun w _ _ ↦ F.softmax_nonneg z w
  rw [F.sum_softmax hF z] at hsum_le; rw [crossEntropyLoss_def, neg_pos]
  exact Real.log_neg (F.softmax_pos hF z v_star) (by linarith [F.softmax_pos hF z u])

/-- Constant logit-shift invariance of `crossEntropyLoss` on any nonempty token set `F`. -/
theorem crossEntropyLoss_add_const {F : Finset V} (hF : F.Nonempty)
    (z : V → ℝ) (c : ℝ) (v_star : V) :
    crossEntropyLoss F (fun v ↦ z v + c) v_star = crossEntropyLoss F z v_star := by
  rw [crossEntropyLoss_eq_logSumExp_sub hF, crossEntropyLoss_eq_logSumExp_sub hF,
    F.logSumExp_add_const hF z c]; ring

end CrossEntropy

/-! ### 2. Constrained-masked temperature softmax and nucleus (`top-p`) filtering -/

section ConstrainedSampling

variable {V : Type*}

/-- Constrained-masked temperature-scaled distribution over `F` with logits `z` and `τ : ℝ`. -/
noncomputable def tempMaskedDist (F : Finset V) (z : V → ℝ) (τ : ℝ) (v : V) : ℝ := by
  classical exact if v ∈ F then F.softmax (fun u ↦ z u / τ) v else 0

lemma tempMaskedDist_def (F : Finset V) (z : V → ℝ) (τ : ℝ) (v : V) :
    tempMaskedDist F z τ v = by
      classical exact if v ∈ F then F.softmax (fun u ↦ z u / τ) v else 0 := rfl

lemma tempMaskedDist_of_mem {F : Finset V} (z : V → ℝ) (τ : ℝ) {v : V} (hv : v ∈ F) :
    tempMaskedDist F z τ v = F.softmax (fun u ↦ z u / τ) v := by
  classical simp [tempMaskedDist_def, hv]

/-- Infeasible tokens `v ∉ F` receive exact probability `0` under constrained decoding. -/
@[simp, grind =] theorem tempMaskedDist_eq_zero_of_not_mem {F : Finset V} (z : V → ℝ) (τ : ℝ)
    {v : V} (hv : v ∉ F) : tempMaskedDist F z τ v = 0 := by classical simp [tempMaskedDist_def, hv]

/-- `tempMaskedDist` is nonnegative everywhere on `V`. -/
theorem tempMaskedDist_nonneg (F : Finset V) (z : V → ℝ) (τ : ℝ) (v : V) :
    0 ≤ tempMaskedDist F z τ v := by
  classical
  by_cases hv : v ∈ F
  · rw [tempMaskedDist_of_mem z τ hv]; exact F.softmax_nonneg _ v
  · rw [tempMaskedDist_eq_zero_of_not_mem z τ hv]

/-- Every feasible token `v ∈ F` receives strictly positive probability under `tempMaskedDist`. -/
theorem tempMaskedDist_pos_of_mem {F : Finset V} (z : V → ℝ) (τ : ℝ) {v : V} (hv : v ∈ F) :
    0 < tempMaskedDist F z τ v := by
  rw [tempMaskedDist_of_mem z τ hv]; exact F.softmax_pos ⟨v, hv⟩ _ v

/-- On any nonempty feasible token set `F`, `tempMaskedDist F z τ` sums to `1` over `F`. -/
@[simp, grind =] theorem sum_tempMaskedDist {F : Finset V} (hF : F.Nonempty) (z : V → ℝ) (τ : ℝ) :
    ∑ v ∈ F, tempMaskedDist F z τ v = 1 :=
  (Finset.sum_congr rfl fun _ hv ↦ tempMaskedDist_of_mem z τ hv).trans (F.sum_softmax hF _)

/-- On any nonempty feasible set `F`, `tempMaskedDist F z τ` is a probability simplex weight. -/
theorem isSimplexWeightOn_tempMaskedDist {F : Finset V} (hF : F.Nonempty) (z : V → ℝ) (τ : ℝ) :
    F.IsSimplexWeightOn (tempMaskedDist F z τ) :=
  ⟨fun v _ ↦ tempMaskedDist_nonneg F z τ v, sum_tempMaskedDist hF z τ⟩

/-- At unit temperature `τ = 1`, `tempMaskedDist` on `nextTokenLogits` equals `nextTokenDist`. -/
theorem tempMaskedDist_one_eq_nextTokenDist {T H d_model d_k d_ff : ℕ} (F : Finset V)
    (emb : V → Fin d_model → ℝ) (ε : ℝ) (layers : List (TransformerLayerParams H d_model d_k d_ff))
    (wOut : V → Fin d_model → ℝ) (bOut : V → ℝ) (validPos : Finset (Fin T)) (lastPos : Fin T)
    (xs : Fin T → V) :
    tempMaskedDist F (nextTokenLogits emb ε layers wOut bOut validPos lastPos xs) 1 =
      nextTokenDist emb ε layers wOut bOut F validPos lastPos xs := by
  ext v; classical
  by_cases hv : v ∈ F
  · rw [tempMaskedDist_of_mem _ _ hv,
      nextTokenDist_of_mem emb ε layers wOut bOut validPos lastPos xs hv]; simp only [div_one]
  · rw [tempMaskedDist_eq_zero_of_not_mem _ _ hv,
      nextTokenDist_eq_zero_of_not_mem emb ε layers wOut bOut validPos lastPos xs hv]

private lemma mul_log_div_tempMaskedDist_eq {F : Finset V} (z : V → ℝ) {u v : V}
    (hu : u ∈ F) (hv : v ∈ F) {τ : ℝ} (hτ : 0 < τ) :
    τ * Real.log (tempMaskedDist F z τ u / tempMaskedDist F z τ v) = z u - z v := by
  have hF : F.Nonempty := ⟨u, hu⟩
  rw [Real.log_div (tempMaskedDist_pos_of_mem z τ hu).ne' (tempMaskedDist_pos_of_mem z τ hv).ne',
    tempMaskedDist_of_mem z τ hu, tempMaskedDist_of_mem z τ hv,
    F.log_softmax hF _ u, F.log_softmax hF _ v]
  have hsub : (z u / τ - F.logSumExp fun w ↦ z w / τ) -
      (z v / τ - F.logSumExp fun w ↦ z w / τ) = (z u - z v) / τ := by ring
  rw [hsub, mul_div_cancel₀ _ hτ.ne']

/-- Log-odds identity: for `u, v ∈ F` and `0 < τ`, the log-odds equal `(z u - z v) / τ`. -/
theorem log_div_tempMaskedDist_eq {F : Finset V} (z : V → ℝ) {u v : V}
    (hu : u ∈ F) (hv : v ∈ F) {τ : ℝ} (hτ : 0 < τ) :
    Real.log (tempMaskedDist F z τ u / tempMaskedDist F z τ v) = (z u - z v) / τ :=
  (eq_div_iff hτ.ne').mpr (by rw [mul_comm]; exact mul_log_div_tempMaskedDist_eq z hu hv hτ)

/-- Strict logit-difference amplification at lower temperature `0 < τ₁ < τ₂` for `z v < z u`. -/
theorem div_tempMaskedDist_lt_of_temp_lt {F : Finset V} (z : V → ℝ) {u v : V}
    (hu : u ∈ F) (hv : v ∈ F) (hz : z v < z u) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) :
    tempMaskedDist F z τ₂ u / tempMaskedDist F z τ₂ v <
      tempMaskedDist F z τ₁ u / tempMaskedDist F z τ₁ v := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans hτ₁₂
  rw [← Real.exp_log (div_pos (tempMaskedDist_pos_of_mem z τ₂ hu)
      (tempMaskedDist_pos_of_mem z τ₂ hv)),
    ← Real.exp_log (div_pos (tempMaskedDist_pos_of_mem z τ₁ hu)
      (tempMaskedDist_pos_of_mem z τ₁ hv)),
    Real.exp_lt_exp, log_div_tempMaskedDist_eq z hu hv hτ₂, log_div_tempMaskedDist_eq z hu hv hτ₁]
  exact div_lt_div_of_pos_left (sub_pos.mpr hz) hτ₁ hτ₁₂

/-- Zero-temperature greedy limit: if `v_star ∈ F` strictly maximizes `z` over `F`, then
`tempMaskedDist F z τ v_star → 1` as `τ → 0⁺`. -/
theorem tendsto_tempMaskedDist_nhdsGT_zero_eq_one {F : Finset V} (z : V → ℝ)
    {v_star : V} (hv_star : v_star ∈ F) (hmax : ∀ u ∈ F, u ≠ v_star → z u < z v_star) :
    Filter.Tendsto (fun τ : ℝ ↦ tempMaskedDist F z τ v_star)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  classical
  have hF : F.Nonempty := ⟨v_star, hv_star⟩
  let H : V → ℝ := fun u ↦ -z u
  have hinf : H v_star = F.inf' hF H := le_antisymm
    (F.le_inf' hF H fun u hu ↦ if hne : u = v_star then hne ▸ le_rfl else
      neg_le_neg (hmax u hu hne).le) (F.inf'_le H hv_star)
  have hground : {u ∈ (F : Set V) | H u = F.inf' hF H} = {v_star} := by
    ext u; simp only [Finset.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨hu, hHu⟩ ↦ ?_, fun h ↦ h ▸ ⟨hv_star, hinf⟩⟩
    by_contra hne
    have hlt : H v_star < H u := neg_lt_neg (hmax u hu hne)
    rw [hinf, hHu] at hlt; exact lt_irrefl _ hlt
  have hsoft := F.tendsto_softmax_neg_mul_atTop_of_eq_inf' hF H hinf
  rw [hground, Set.ncard_singleton, Nat.cast_one, inv_one] at hsoft
  refine (hsoft.comp tendsto_inv_nhdsGT_zero).congr fun τ ↦ ?_
  simp only [Function.comp_apply, tempMaskedDist_of_mem z τ hv_star, H]
  congr 1; ext u; rw [div_eq_inv_mul]; ring

/-- `IsValidNucleus F q p S` states that `S` is a smallest-cardinality subset of `F` whose
cumulative probability under `q` reaches `p`. -/
def IsValidNucleus (F : Finset V) (q : V → ℝ) (p : ℝ) (S : Finset V) : Prop :=
  S ⊆ F ∧ p ≤ (∑ v ∈ S, q v) ∧ ∀ S' ⊆ F, p ≤ (∑ v ∈ S', q v) → S.card ≤ S'.card

lemma isValidNucleus_def (F : Finset V) (q : V → ℝ) (p : ℝ) (S : Finset V) :
    IsValidNucleus F q p S =
      (S ⊆ F ∧ p ≤ (∑ v ∈ S, q v) ∧ ∀ S' ⊆ F, p ≤ (∑ v ∈ S', q v) → S.card ≤ S'.card) := rfl

@[simp, grind =] lemma isValidNucleus_iff {F : Finset V} {q : V → ℝ} {p : ℝ} {S : Finset V} :
    IsValidNucleus F q p S ↔
      S ⊆ F ∧ p ≤ (∑ v ∈ S, q v) ∧ ∀ S' ⊆ F, p ≤ (∑ v ∈ S', q v) → S.card ≤ S'.card := Iff.rfl

/-- Every valid nucleus `S` for threshold `0 < p` is nonempty. -/
theorem IsValidNucleus.nonempty {F : Finset V} {q : V → ℝ} {p : ℝ} {S : Finset V}
    (hS : IsValidNucleus F q p S) (hp : 0 < p) : S.Nonempty := by
  refine Finset.nonempty_iff_ne_empty.mpr ?_
  rintro rfl; exact not_lt_of_ge (by simpa using hS.2.1) hp

/-- Cardinality minimality excludes zero-probability tokens from any valid nucleus `S`. -/
theorem IsValidNucleus.pos_of_mem {F : Finset V} {q : V → ℝ} {p : ℝ} {S : Finset V}
    (hq : ∀ u ∈ F, 0 ≤ q u) (hS : IsValidNucleus F q p S) {v : V} (hv : v ∈ S) : 0 < q v := by
  classical
  refine lt_of_le_of_ne (hq v (hS.1 hv)) fun hzero ↦ ?_
  have heq := Finset.add_sum_erase S q hv
  rw [← hzero, zero_add] at heq
  exact not_lt_of_ge
    (hS.2.2 (S.erase v) ((Finset.erase_subset v S).trans hS.1) (hS.2.1.trans_eq heq.symm))
    (Finset.card_erase_lt_of_mem hv)

/-- Existence and nonemptiness of a valid nucleus subset for any simplex weight `q` on `F` and
`0 < p ≤ 1`. -/
theorem exists_isValidNucleus {F : Finset V} {q : V → ℝ}
    (hq : F.IsSimplexWeightOn q) {p : ℝ} (hp_pos : 0 < p) (hp_le : p ≤ 1) :
    ∃ S : Finset V, S.Nonempty ∧ IsValidNucleus F q p S := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ S : Finset V, S ⊆ F ∧ p ≤ (∑ v ∈ S, q v) ∧ S.card = k
  have hex : ∃ k : ℕ, P k := ⟨F.card, F, Finset.Subset.refl F, hp_le.trans_eq hq.2.symm, rfl⟩
  obtain ⟨S, hSF, hSp, hScard⟩ := Nat.find_spec hex
  have hvalid : IsValidNucleus F q p S :=
    ⟨hSF, hSp, fun S' hS'F hS'p ↦ hScard ▸ Nat.find_min' hex ⟨S', hS'F, hS'p, rfl⟩⟩
  exact ⟨S, hvalid.nonempty hp_pos, hvalid⟩

/-- Renormalized nucleus (`top-p`) distribution restricting `q` to `S` and dividing by
`∑ u ∈ S, q u` (assigning `0` outside `S`). -/
noncomputable def nucleusRenormDist (S : Finset V) (q : V → ℝ) (v : V) : ℝ := by
  classical exact if v ∈ S then q v / (∑ u ∈ S, q u) else 0

lemma nucleusRenormDist_def (S : Finset V) (q : V → ℝ) (v : V) :
    nucleusRenormDist S q v =
      by classical exact if v ∈ S then q v / (∑ u ∈ S, q u) else 0 := rfl

lemma nucleusRenormDist_of_mem {S : Finset V} (q : V → ℝ) {v : V} (hv : v ∈ S) :
    nucleusRenormDist S q v = q v / (∑ u ∈ S, q u) := by
  classical simp [nucleusRenormDist_def, hv]

@[simp, grind =] lemma nucleusRenormDist_eq_zero_of_not_mem {S : Finset V} (q : V → ℝ)
    {v : V} (hv : v ∉ S) : nucleusRenormDist S q v = 0 := by
  classical simp [nucleusRenormDist_def, hv]

/-- Whenever `q ≥ 0` on `S` with `0 < ∑ u ∈ S, q u`, `nucleusRenormDist S q` is a simplex weight. -/
theorem isSimplexWeightOn_nucleusRenormDist {S : Finset V} {q : V → ℝ}
    (hq_nonneg : ∀ v ∈ S, 0 ≤ q v) (hsum_pos : 0 < ∑ u ∈ S, q u) :
    S.IsSimplexWeightOn (nucleusRenormDist S q) := by
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · rw [nucleusRenormDist_of_mem q hv]; exact div_nonneg (hq_nonneg v hv) hsum_pos.le
  · rw [(Finset.sum_congr rfl fun v hv ↦ nucleusRenormDist_of_mem q hv), ← Finset.sum_div,
      div_self hsum_pos.ne']

private lemma subset_eq_self_of_sum_ge_one {F S : Finset V} {q : V → ℝ}
    (hq_pos : ∀ v ∈ F, 0 < q v) (hq_sum : ∑ v ∈ F, q v = 1)
    (hSF : S ⊆ F) (hS_one : 1 ≤ ∑ v ∈ S, q v) : S = F := by
  classical
  by_contra hne
  obtain ⟨v₀, hv₀F, hv₀S⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hSF, hne⟩)
  have hins_le : ∑ v ∈ insert v₀ S, q v ≤ ∑ v ∈ F, q v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hv₀F, hSF⟩)
      fun v hv _ ↦ (hq_pos v hv).le
  rw [Finset.sum_insert hv₀S, hq_sum] at hins_le
  linarith [hq_pos v₀ hv₀F]

/-- Uniqueness of the `p = 1` nucleus: for strictly positive `q` summing to `1` on `F`, `S = F`. -/
theorem validNucleus_eq_self_of_p_eq_one {F S : Finset V} {q : V → ℝ}
    (hq_pos : ∀ v ∈ F, 0 < q v) (hq_sum : ∑ v ∈ F, q v = 1) (hS : IsValidNucleus F q 1 S) :
    S = F :=
  subset_eq_self_of_sum_ge_one hq_pos hq_sum hS.1 hS.2.1

/-- Complete characterization at `p = 1`: on nonempty `F`, `IsValidNucleus F (tempMaskedDist F z τ)
1 S ↔ S = F`. -/
theorem isValidNucleus_tempMaskedDist_one_iff {F : Finset V} (hF : F.Nonempty)
    (z : V → ℝ) (τ : ℝ) (S : Finset V) :
    IsValidNucleus F (tempMaskedDist F z τ) 1 S ↔ S = F := by
  refine ⟨validNucleus_eq_self_of_p_eq_one
    (fun v hv ↦ tempMaskedDist_pos_of_mem z τ hv) (sum_tempMaskedDist hF z τ), ?_⟩
  intro hSF; subst S
  refine ⟨Finset.Subset.refl F, (sum_tempMaskedDist hF z τ).ge, fun S' hS'F hS'1 ↦ ?_⟩
  rw [subset_eq_self_of_sum_ge_one (fun v hv ↦ tempMaskedDist_pos_of_mem z τ hv)
    (sum_tempMaskedDist hF z τ) hS'F hS'1]

/-- Unmodified `(T, p) = (1, 1)` recovery: `nucleusRenormDist F (tempMaskedDist F z 1) =
tempMaskedDist F z 1`. -/
theorem nucleusRenormDist_one_one_eq_tempMaskedDist {F : Finset V} (hF : F.Nonempty) (z : V → ℝ) :
    nucleusRenormDist F (tempMaskedDist F z 1) = tempMaskedDist F z 1 := by
  ext v; classical
  by_cases hv : v ∈ F
  · rw [nucleusRenormDist_of_mem _ hv, sum_tempMaskedDist hF z 1, div_one]
  · rw [nucleusRenormDist_eq_zero_of_not_mem _ hv, tempMaskedDist_eq_zero_of_not_mem z 1 hv]

end ConstrainedSampling

/-! ### 3. Best-of-$K_s$ sampling-based makespan search -/

section BestOfKSearch

variable {α : Type*}

/-- Reported best-of-$K_s$ makespan over `K_s` candidate completions `samples : Fin K_s → α`
(guarded by `0 < K_s`), where `samples ⟨0, hK⟩` is the deterministic greedy completion. -/
noncomputable def bestOfKMakespan {K_s : ℕ} (hK : 0 < K_s) (samples : Fin K_s → α)
    (makespanOf : α → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin K_s)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    (makespanOf ∘ samples)

lemma bestOfKMakespan_def {K_s : ℕ} (hK : 0 < K_s) (samples : Fin K_s → α) (makespanOf : α → ℝ) :
    bestOfKMakespan hK samples makespanOf =
      (Finset.univ : Finset (Fin K_s)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
        (makespanOf ∘ samples) := rfl

/-- `bestOfKMakespan` is at most the makespan of every evaluated sample `i : Fin K_s`. -/
theorem bestOfKMakespan_le_sample {K_s : ℕ} (hK : 0 < K_s) (samples : Fin K_s → α)
    (makespanOf : α → ℝ) (i : Fin K_s) :
    bestOfKMakespan hK samples makespanOf ≤ makespanOf (samples i) :=
  Finset.inf'_le (makespanOf ∘ samples) (Finset.mem_univ i)

/-- Best-of-$K_s$ dominance over greedy decoding (`samples ⟨0, hK⟩`). -/
theorem bestOfKMakespan_le_greedy {K_s : ℕ} (hK : 0 < K_s) (samples : Fin K_s → α)
    (makespanOf : α → ℝ) :
    bestOfKMakespan hK samples makespanOf ≤ makespanOf (samples ⟨0, hK⟩) :=
  bestOfKMakespan_le_sample hK samples makespanOf ⟨0, hK⟩

/-- Finite attainment: some candidate schedule `samples i` achieves `bestOfKMakespan` exactly. -/
theorem exists_sample_eq_bestOfKMakespan {K_s : ℕ} (hK : 0 < K_s) (samples : Fin K_s → α)
    (makespanOf : α → ℝ) :
    ∃ i : Fin K_s, makespanOf (samples i) = bestOfKMakespan hK samples makespanOf := by
  obtain ⟨i, _, hi⟩ := (Finset.univ : Finset (Fin K_s)).exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (makespanOf ∘ samples)
  exact ⟨i, hi.symm⟩

/-- Universal lower-bound characterization of `bestOfKMakespan`. -/
theorem le_bestOfKMakespan_iff {K_s : ℕ} (hK : 0 < K_s) (samples : Fin K_s → α)
    (makespanOf : α → ℝ) {c : ℝ} :
    c ≤ bestOfKMakespan hK samples makespanOf ↔ ∀ i : Fin K_s, c ≤ makespanOf (samples i) :=
  ⟨fun hc i ↦ hc.trans (bestOfKMakespan_le_sample hK samples makespanOf i),
    fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i⟩

/-- Sample-budget monotonicity: increasing `K₁` to `K₂` (`K₁ ≤ K₂`) on a nested prefix of rollouts
can only decrease or preserve `bestOfKMakespan`. -/
theorem bestOfKMakespan_mono_budget {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hle : K₁ ≤ K₂)
    (samples : Fin K₂ → α) (makespanOf : α → ℝ) :
    bestOfKMakespan hK₂ samples makespanOf ≤
      bestOfKMakespan hK₁ (fun i ↦ samples (Fin.castLE hle i)) makespanOf :=
  (le_bestOfKMakespan_iff hK₁ _ _).mpr fun i ↦
    bestOfKMakespan_le_sample hK₂ samples makespanOf (Fin.castLE hle i)

end BestOfKSearch

end Papers.arxiv_2608_29690
