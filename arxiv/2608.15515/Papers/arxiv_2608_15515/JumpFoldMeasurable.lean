module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.JumpFold
public import Papers.arxiv_2608_15515.PoissonSpace

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Dyadic Approximation and Filtration Measurability for Jump Folds

Dyadic cell extraction on `PointConfig (ℝ × ℝ)` and joint / filtration measurability of
time-ordered jump folds `jumpFoldLt` and `jumpFoldLe` (`arXiv:2608.15515`, Sections 2.2 and 3.1),
formalized in Lean with standard Lean axioms.

## Main declarations

- `extractCoord`, `dyadicCells`, `cellRect`, `pickFullCell`: dyadic coordinate extraction from
  `PointConfig (ℝ × ℝ)` windows.
- `measurable_jumpFoldLt`, `measurable_jumpFoldLe`: joint `(t, ω)` measurability of jump folds.
- `restrictToTime`, `measurable_restrictToTime_revFiltration`, `mem_of_revFiltration_insertPt`,
  `measurable_jumpFoldLe_revFiltration`, `jumpFoldLe_restrictToTime_eq`: restriction to time
  `t`, past-point invariance, and `revFiltration`-adaptedness of `jumpFoldLe`.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 2.2 and 3.1).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section JumpFoldMeasurable

/-- Extract the coordinate integral `∫⁻ p in R, ofReal (f p) ∂η` as a real number. -/
def extractCoord (R : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (η : PointConfig (ℝ × ℝ)) : ℝ :=
  (∫⁻ p in R, ENNReal.ofReal (f p) ∂η.toMeasure).toReal

/-- Definitional unfolding of `extractCoord`. -/
lemma extractCoord_def (R : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (η : PointConfig (ℝ × ℝ)) :
    extractCoord R f η = (∫⁻ p in R, ENNReal.ofReal (f p) ∂η.toMeasure).toReal := rfl

lemma measurable_extractCoord {R : Set (ℝ × ℝ)} (hRb : Bornology.IsBounded R)
    (hRm : MeasurableSet R) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable (extractCoord R f) := by
  have heq : (fun η : PointConfig (ℝ × ℝ) ↦ ∫⁻ p in R, ENNReal.ofReal (f p) ∂η.toMeasure) =
      ({μ : Measure (ℝ × ℝ) | μ R < ∞}.indicator
        (fun μ ↦ ∫⁻ x in R, ENNReal.ofReal (f x) ∂μ)) ∘ PointConfig.toMeasure := by
    ext η; have hlt : η.toMeasure R < ∞ := by
      rw [PointConfig.toMeasure_apply η hRm]
      exact ENat.toENNReal_lt.mpr (η.finite_inter hRb).encard_lt_top
    simp [hlt]
  have heq' : extractCoord R f = ENNReal.toReal ∘
      (({μ : Measure (ℝ × ℝ) | μ R < ∞}.indicator
        (fun μ ↦ ∫⁻ x in R, ENNReal.ofReal (f x) ∂μ)) ∘ PointConfig.toMeasure) := by
    ext η; exact congrArg ENNReal.toReal (congrFun heq η)
  rw [heq']
  exact ((Measure.measurable_indicator_lt_top_setLIntegral hRm
    ((ENNReal.measurable_ofReal.comp hf).comp measurable_fst)).comp
      PointConfig.measurable_toMeasure).ennreal_toReal

lemma extractCoord_singleton {R : Set (ℝ × ℝ)} (hRm : MeasurableSet R)
    (η : PointConfig (ℝ × ℝ)) (p : ℝ × ℝ) (hsingle : η.pts ∩ R = {p})
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hfp : 0 ≤ f p) : extractCoord R f η = f p := by
  have hp_mem : p ∈ η.pts ∧ p ∈ R := hsingle.symm.subset rfl
  rw [extractCoord_def, ← lintegral_indicator hRm]
  have h_ind : R.indicator (fun q ↦ ENNReal.ofReal (f q)) =
      R.indicator (ENNReal.ofReal ∘ f) := rfl
  rw [h_ind, η.lintegral_toMeasure ((ENNReal.measurable_ofReal.comp hf).indicator hRm),
    tsum_eq_single ⟨p, hp_mem.1⟩]
  · simp [hp_mem.2, ENNReal.toReal_ofReal hfp]
  · rintro ⟨q, hq⟩ hne; simp [show q ∉ R from fun hm ↦ hne (Subtype.ext
      (by have : q ∈ η.pts ∩ R := ⟨hq, hm⟩; rwa [hsingle, Set.mem_singleton_iff] at this))]

private lemma pairwise_flatMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {L : List α} {f : α → List β} (hL : L.Pairwise R) (hf : ∀ a ∈ L, (f a).Pairwise S)
    (hcross : ∀ a₁ ∈ L, ∀ a₂ ∈ L, R a₁ a₂ → ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, S b₁ b₂) :
    (L.flatMap f).Pairwise S := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hL; rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hf a List.mem_cons_self, ih hL.2 (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
      (fun x hx y hy hxy ↦ hcross x (List.mem_cons_of_mem a hx) y
        (List.mem_cons_of_mem a hy) hxy), fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    rcases List.mem_flatMap.mp hb₂ with ⟨a₂, ha₂, hb₂⟩
    exact hcross a List.mem_cons_self a₂ (List.mem_cons_of_mem a ha₂) (hL.1 a₂ ha₂) b₁ hb₁ b₂ hb₂

private lemma pairwise_finRange_lt (N : ℕ) : (List.finRange N).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa using hij

/-- Lexicographically ordered list of dyadic time-coordinate-height cells at depth `k`. -/
def dyadicCells (n k : ℕ) : List (Fin (2 ^ k) × Fin n × Fin (2 ^ k)) :=
  (List.finRange (2 ^ k)).flatMap fun m ↦
    (List.finRange n).flatMap fun i ↦ (List.finRange (2 ^ k)).map fun r ↦ (m, i, r)

/-- Definitional unfolding of `dyadicCells`. -/
lemma dyadicCells_def (n k : ℕ) :
    dyadicCells n k = (List.finRange (2 ^ k)).flatMap fun m ↦
      (List.finRange n).flatMap fun i ↦ (List.finRange (2 ^ k)).map fun r ↦ (m, i, r) := rfl

private def cellOrderKey {n k : ℕ} (c : Fin (2 ^ k) × Fin n × Fin (2 ^ k)) : TaggedJumpPt n :=
  mkTaggedPt (c.1 : ℝ) c.2.1 (c.2.2 : ℝ)

private lemma pairwise_dyadicCells {n k : ℕ} :
    (dyadicCells n k).Pairwise (fun c₁ c₂ ↦ cellOrderKey c₁ < cellOrderKey c₂) :=
  pairwise_flatMap (pairwise_finRange_lt (2 ^ k)) (fun m _ ↦
    pairwise_flatMap (pairwise_finRange_lt n) (fun i _ ↦
      List.pairwise_map.mpr ((pairwise_finRange_lt (2 ^ k)).imp fun {r₁ r₂} hr ↦
        (mkTaggedPt_lt_iff _ _ _ _ _ _).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Nat.cast_lt.mpr hr⟩⟩)))
      (fun i₁ _ i₂ _ hi b₁ hb₁ b₂ hb₂ ↦ by
        rcases List.mem_map.mp hb₁ with ⟨r₁, _, rfl⟩
        rcases List.mem_map.mp hb₂ with ⟨r₂, _, rfl⟩
        exact (mkTaggedPt_lt_iff _ _ _ _ _ _).mpr (Or.inr ⟨rfl, Or.inl hi⟩)))
    (fun m₁ _ m₂ _ hm b₁ hb₁ b₂ hb₂ ↦ by
      simp only [List.mem_flatMap, List.mem_map] at hb₁ hb₂
      rcases hb₁ with ⟨i₁, _, r₁, _, rfl⟩; rcases hb₂ with ⟨i₂, _, r₂, _, rfl⟩
      exact (mkTaggedPt_lt_iff _ _ _ _ _ _).mpr (Or.inl (Nat.cast_lt.mpr hm)))

private lemma dyadic_unit_partition {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (k : ℕ) :
    ∃! m : Fin (2 ^ k), (m : ℝ) / (2 : ℝ) ^ k < x ∧ x ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set c : ℕ := Nat.ceil (x * (2 : ℝ) ^ k)
  have hc_pos : 0 < c := Nat.ceil_pos.mpr (mul_pos hx0 h2pos)
  have hc_le : c ≤ 2 ^ k := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hx1 h2pos.le)
  have hlt_ceil : (c : ℝ) - 1 < x * (2 : ℝ) ^ k :=
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (mul_pos hx0 h2pos).le)
  have hle_ceil : x * (2 : ℝ) ^ k ≤ (c : ℝ) := Nat.le_ceil _
  refine ⟨⟨c - 1, lt_of_lt_of_le (Nat.sub_lt hc_pos zero_lt_one) hc_le⟩,
    ⟨by rw [Nat.cast_pred hc_pos, div_lt_iff₀ h2pos]; linarith,
     by rw [show ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) by rw [Nat.cast_pred hc_pos]; ring,
          le_div_iff₀ h2pos]; exact hle_ceil⟩,
    fun m' ⟨hm'1, hm'2⟩ ↦ Fin.ext (by
      have h1 : (m' : ℕ) < c := by exact_mod_cast ((div_lt_iff₀ h2pos).mp hm'1).trans_le hle_ceil
      have h2_real' : (c : ℝ) - 1 < ((m' : ℕ) : ℝ) + 1 :=
        hlt_ceil.trans_le ((le_div_iff₀ h2pos).mp hm'2)
      have h2' : c < m' + 2 := by exact_mod_cast (by linarith : (c : ℝ) < ((m' : ℕ) : ℝ) + 2)
      dsimp only
      omega)⟩

/-- Dyadic time-height rectangle at level `k` indexed by `(m, r)` in `(0, T) × (0, M]`. -/
def cellRect (T M : ℝ) (k : ℕ) (m r : Fin (2 ^ k)) : Set (ℝ × ℝ) :=
  (Set.Ioo 0 T ∩ Set.Ioc ((m : ℝ) / (2 : ℝ) ^ k * T) (((m : ℝ) + 1) / (2 : ℝ) ^ k * T)) ×ˢ
    Set.Ioc ((r : ℝ) / (2 : ℝ) ^ k * M) (((r : ℝ) + 1) / (2 : ℝ) ^ k * M)

/-- Definitional unfolding of `cellRect`. -/
lemma cellRect_def (T M : ℝ) (k : ℕ) (m r : Fin (2 ^ k)) :
    cellRect T M k m r =
      (Set.Ioo 0 T ∩ Set.Ioc ((m : ℝ) / (2 : ℝ) ^ k * T) (((m : ℝ) + 1) / (2 : ℝ) ^ k * T)) ×ˢ
        Set.Ioc ((r : ℝ) / (2 : ℝ) ^ k * M) (((r : ℝ) + 1) / (2 : ℝ) ^ k * M) := rfl

lemma measurableSet_cellRect (T M : ℝ) (k : ℕ) (m r : Fin (2 ^ k)) :
    MeasurableSet (cellRect T M k m r) :=
  (measurableSet_Ioo.inter measurableSet_Ioc).prod measurableSet_Ioc

lemma isBounded_cellRect (T M : ℝ) (k : ℕ) (m r : Fin (2 ^ k)) :
    Bornology.IsBounded (cellRect T M k m r) :=
  ((Metric.isBounded_Ioo 0 T).subset Set.inter_subset_left).prod (Metric.isBounded_Ioc _ _)

private lemma exists_unique_cellRect {T M : ℝ} (hT : 0 < T) (hM : 0 < M) (k : ℕ)
    {s z : ℝ} (hs : s ∈ Set.Ioo 0 T) (hz : z ∈ Set.Ioc 0 M) :
    ∃! mr : Fin (2 ^ k) × Fin (2 ^ k), (s, z) ∈ cellRect T M k mr.1 mr.2 := by
  obtain ⟨m, hm, hm_uniq⟩ :=
    dyadic_unit_partition (div_pos hs.1 hT) (div_le_one_of_le₀ hs.2.le hT.le) k
  obtain ⟨r, hr, hr_uniq⟩ :=
    dyadic_unit_partition (div_pos hz.1 hM) (div_le_one_of_le₀ hz.2 hM.le) k
  exact ⟨(m, r),
    ⟨⟨hs, (lt_div_iff₀ hT).mp hm.1, (div_le_iff₀ hT).mp hm.2⟩,
      (lt_div_iff₀ hM).mp hr.1, (div_le_iff₀ hM).mp hr.2⟩,
    fun ⟨m', r'⟩ ⟨⟨_, hm'⟩, hr'⟩ ↦
      Prod.ext
        (hm_uniq m' ⟨(lt_div_iff₀ hT).mpr (hm'.1 : (m' : ℝ) / 2 ^ k * T < s),
          (div_le_iff₀ hT).mpr (hm'.2 : s ≤ ((m' : ℝ) + 1) / 2 ^ k * T)⟩)
        (hr_uniq r' ⟨(lt_div_iff₀ hM).mpr (hr'.1 : (r' : ℝ) / 2 ^ k * M < z),
          (div_le_iff₀ hM).mpr (hr'.2 : z ≤ ((r' : ℝ) + 1) / 2 ^ k * M)⟩)⟩

lemma measurable_of_eventually_eq_countable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {f : ℕ → Ω → α} {g : Ω → α} (hf : ∀ k, Measurable (f k))
    (hlim : ∀ ω, ∃ K, ∀ k ≥ K, f k ω = g ω) : Measurable g := by
  refine measurable_to_countable' fun y ↦ ?_
  rw [show g ⁻¹' {y} = ⋃ K : ℕ, ⋂ k ≥ K, f k ⁻¹' {y} from by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨K₀, hK₀⟩ := hlim ω
    exact ⟨fun hy ↦ ⟨K₀, fun k hk ↦ (hK₀ k hk).trans hy⟩,
      fun ⟨K, hK⟩ ↦ (hK₀ _ (le_max_right K K₀)).symm.trans (hK _ (le_max_left K K₀))⟩]
  exact MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ (hf k) (measurableSet_singleton y)

private lemma exists_pow_div_lt_finset {α : Type*} (c : ℝ) (hc : 0 ≤ c) (S : Finset α)
    (f : α → ℝ) : ∃ K : ℕ, ∀ x ∈ S, 0 < f x → c / (2 : ℝ) ^ K < f x := by
  classical
  choose K hK using fun x : α ↦ (by
    by_cases hx : 0 < f x
    · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hx (by positivity : (0 : ℝ) < max c 1))
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨K, fun _ ↦ lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_left c 1)
        (by positivity)) ?_⟩
      have hK' := (lt_div_iff₀ (by positivity : (0 : ℝ) < max c 1)).mp hK
      rwa [one_div_pow, one_div_mul_eq_div] at hK'
    · exact ⟨0, fun h ↦ absurd h hx⟩ : ∃ K : ℕ, 0 < f x → c / (2 : ℝ) ^ K < f x)
  exact ⟨S.sup K, fun x hx hfx ↦ lt_of_le_of_lt (div_le_div_of_nonneg_left hc (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hx))) (hK x hfx)⟩

private lemma eq_of_mem_Ioc_dyadic {a b L : ℝ} {m k K : ℕ} (hL : 0 ≤ L) (hk : K ≤ k)
    (ha : a ∈ Set.Ioc ((m : ℝ) / (2 : ℝ) ^ k * L) (((m : ℝ) + 1) / (2 : ℝ) ^ k * L))
    (hb : b ∈ Set.Ioc ((m : ℝ) / (2 : ℝ) ^ k * L) (((m : ℝ) + 1) / (2 : ℝ) ^ k * L))
    (hlt1 : a < b → L / (2 : ℝ) ^ K < b - a) (hlt2 : b < a → L / (2 : ℝ) ^ K < a - b) : a = b := by
  by_contra hne
  have hpow : L / (2 : ℝ) ^ k ≤ L / (2 : ℝ) ^ K :=
    div_le_div_of_nonneg_left hL (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have hwid : ((m : ℝ) + 1) / (2 : ℝ) ^ k * L - (m : ℝ) / (2 : ℝ) ^ k * L = L / (2 : ℝ) ^ k := by
    ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hlt1 hlt; linarith [ha.1, ha.2, hb.1, hb.2]
  · have := hlt2 hgt; linarith [ha.1, ha.2, hb.1, hb.2]

/-- Extract the unique tagged point of `ω` in the dyadic cell `c` when its cardinality is `1`. -/
def pickFullCell {n : ℕ} (T M : ℝ) (ω : CubePoissonSpace n) (k : ℕ)
    (c : Fin (2 ^ k) × Fin n × Fin (2 ^ k)) : Option (TaggedJumpPt n) :=
  let R := cellRect T M k c.1 c.2.2
  if ((ω.2 c.2.1).pts ∩ R).ncard = 1 then
    some (mkTaggedPt (extractCoord R Prod.fst (ω.2 c.2.1)) c.2.1
      (extractCoord R Prod.snd (ω.2 c.2.1)))
  else none

/-- Definitional unfolding of `pickFullCell`. -/
lemma pickFullCell_def {n : ℕ} (T M : ℝ) (ω : CubePoissonSpace n) (k : ℕ)
    (c : Fin (2 ^ k) × Fin n × Fin (2 ^ k)) :
    pickFullCell T M ω k c =
      let R := cellRect T M k c.1 c.2.2
      if ((ω.2 c.2.1).pts ∩ R).ncard = 1 then
        some (mkTaggedPt (extractCoord R Prod.fst (ω.2 c.2.1)) c.2.1
          (extractCoord R Prod.snd (ω.2 c.2.1)))
      else none := rfl

private lemma pickFullCell_spec {n : ℕ} {T M : ℝ} (hM : 0 < M) {ω : CubePoissonSpace n} {k : ℕ}
    {m : Fin (2 ^ k)} {i : Fin n} {r : Fin (2 ^ k)} {p : TaggedJumpPt n}
    (h : pickFullCell T M ω k (m, i, r) = some p) :
    ∃ q ∈ (ω.2 i).pts ∩ cellRect T M k m r, p = mkTaggedPt q.1 i q.2 := by
  dsimp only [pickFullCell] at h; split_ifs at h with hcond
  obtain ⟨q₀, hq₀⟩ := Set.ncard_eq_one.mp hcond
  have hq₀_mem : q₀ ∈ (ω.2 i).pts ∩ cellRect T M k m r := hq₀.symm.subset rfl
  have hq₀_z : 0 ≤ q₀.2 :=
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) hM.le).trans hq₀_mem.2.2.1.le
  exact ⟨q₀, hq₀_mem, by
    rw [← Option.some.inj h, extractCoord_singleton (measurableSet_cellRect T M k m r) (ω.2 i) q₀
        hq₀ measurable_fst hq₀_mem.2.1.1.1.le,
      extractCoord_singleton (measurableSet_cellRect T M k m r) (ω.2 i) q₀ hq₀
        measurable_snd hq₀_z]⟩

lemma dyadicCells_sort_eq {n : ℕ} {T M : ℝ} (hT : 0 < T) (hM : 0 < M)
    (ω : CubePoissonSpace n) :
    ∃ K, ∀ k ≥ K,
      (taggedJumpPoints T M ω).sort (· ≤ ·) =
        (dyadicCells n k).filterMap (pickFullCell T M ω k) := by
  classical
  let S := taggedJumpPoints T M ω
  obtain ⟨K₁, hK₁⟩ := exists_pow_div_lt_finset T hT.le (S ×ˢ S)
    (fun pq : TaggedJumpPt n × TaggedJumpPt n ↦ (ofLex pq.2).1 - (ofLex pq.1).1)
  obtain ⟨K₂, hK₂⟩ := exists_pow_div_lt_finset M hM.le (S ×ˢ S)
    (fun pq : TaggedJumpPt n × TaggedJumpPt n ↦
      (ofLex (ofLex pq.2).2).2 - (ofLex (ofLex pq.1).2).2)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hk₁ := le_trans (le_max_left _ _) hk; have hk₂ := le_trans (le_max_right _ _) hk
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let L₁ := (dyadicCells n k).filterMap (pickFullCell T M ω k); let L₂ := S.sort (· ≤ ·)
  have hmem_iff : ∀ p : TaggedJumpPt n, p ∈ L₁ ↔ p ∈ L₂ := by
    intro p; rw [← mkTaggedPt_ofLex p, List.mem_filterMap, Finset.mem_sort]
    set s := (ofLex p).1; set i := (ofLex (ofLex p).2).1; set z := (ofLex (ofLex p).2).2
    refine ⟨fun ⟨⟨m, i', r⟩, _, hpick⟩ ↦ ?_, fun hpS ↦ ?_⟩
    · obtain ⟨q₀, hq₀_mem, hmk⟩ := pickFullCell_spec hM hpick
      rcases mkTaggedPt_inj hmk with ⟨hs_eq, hi_eq, hz_eq⟩
      rw [hs_eq, hi_eq, hz_eq]
      have hq₀_z : q₀.2 ∈ Set.Ioc 0 M :=
        ⟨(mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) hM.le).trans_lt
          hq₀_mem.2.2.1, hq₀_mem.2.2.2.trans (mul_le_of_le_one_left hM.le
            ((div_le_one h2pos).mpr (by exact_mod_cast Nat.succ_le_of_lt r.isLt)))⟩
      exact (mem_taggedJumpPoints T M ω q₀.1 i' q₀.2).mpr ⟨hq₀_mem.1, hq₀_mem.2.1.1, hq₀_z⟩
    · have hmem := (mem_taggedJumpPoints T M ω s i z).mp hpS
      obtain ⟨⟨m, r⟩, hmr, _⟩ := exists_unique_cellRect hT hM k hmem.2.1 hmem.2.2
      have hsingle : (ω.2 i).pts ∩ cellRect T M k m r = {(s, z)} := by
        ext ⟨s', z'⟩; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hpts', hR'⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨hmem.1, hmr⟩⟩
        have hq_z : (s', z').2 ∈ Set.Ioc 0 M :=
          ⟨(mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) hM.le).trans_lt hR'.2.1,
           hR'.2.2.trans (mul_le_of_le_one_left hM.le
             ((div_le_one h2pos).mpr (by exact_mod_cast Nat.succ_le_of_lt r.isLt)))⟩
        have hqS := (mem_taggedJumpPoints T M ω s' i z').mpr ⟨hpts', hR'.1.1, hq_z⟩
        exact Prod.ext
          (eq_of_mem_Ioc_dyadic hT.le hk₁ hR'.1.2 hmr.1.2
            (fun h ↦ hK₁ (mkTaggedPt s' i z', mkTaggedPt s i z)
              (Finset.mem_product.mpr ⟨hqS, hpS⟩) (sub_pos.mpr h))
            (fun h ↦ hK₁ (mkTaggedPt s i z, mkTaggedPt s' i z')
              (Finset.mem_product.mpr ⟨hpS, hqS⟩) (sub_pos.mpr h)))
          (eq_of_mem_Ioc_dyadic hM.le hk₂ hR'.2 hmr.2
            (fun h ↦ hK₂ (mkTaggedPt s' i z', mkTaggedPt s i z)
              (Finset.mem_product.mpr ⟨hqS, hpS⟩) (sub_pos.mpr h))
            (fun h ↦ hK₂ (mkTaggedPt s i z, mkTaggedPt s' i z')
              (Finset.mem_product.mpr ⟨hpS, hqS⟩) (sub_pos.mpr h)))
      refine ⟨(m, i, r), by simp [dyadicCells], ?_⟩; dsimp only [pickFullCell]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (by rw [hsingle, Set.ncard_singleton]) hnot),
        extractCoord_singleton (measurableSet_cellRect T M k m r) (ω.2 i) (s, z) hsingle
          measurable_fst hmem.2.1.1.le,
        extractCoord_singleton (measurableSet_cellRect T M k m r) (ω.2 i) (s, z) hsingle
          measurable_snd hmem.2.2.1.le]
  have hpair₁ : L₁.Pairwise (· < ·) := by
    rw [List.pairwise_filterMap]; refine pairwise_dyadicCells.imp ?_
    rintro ⟨m₁, i₁, r₁⟩ ⟨m₂, i₂, r₂⟩ hc₁₂ p₁ hp₁ p₂ hp₂
    have hp₁S := (Finset.mem_sort (· ≤ ·)).mp ((hmem_iff p₁).mp
      (List.mem_filterMap.mpr ⟨(m₁, i₁, r₁), by simp [dyadicCells], hp₁⟩))
    have hp₂S := (Finset.mem_sort (· ≤ ·)).mp ((hmem_iff p₂).mp
      (List.mem_filterMap.mpr ⟨(m₂, i₂, r₂), by simp [dyadicCells], hp₂⟩))
    obtain ⟨q₁, hq₁_mem, rfl⟩ := pickFullCell_spec hM hp₁
    obtain ⟨q₂, hq₂_mem, rfl⟩ := pickFullCell_spec hM hp₂
    have hq_le : m₁ = m₂ → q₁.1 ≤ q₂.1 := by
      rintro rfl; by_contra hgt; push Not at hgt
      exact absurd (eq_of_mem_Ioc_dyadic hT.le hk₁ hq₂_mem.2.1.2 hq₁_mem.2.1.2
        (fun h ↦ hK₁ (mkTaggedPt q₂.1 i₂ q₂.2, mkTaggedPt q₁.1 i₁ q₁.2)
          (Finset.mem_product.mpr ⟨hp₂S, hp₁S⟩) (sub_pos.mpr h))
        (fun h ↦ hK₁ (mkTaggedPt q₁.1 i₁ q₁.2, mkTaggedPt q₂.1 i₂ q₂.2)
          (Finset.mem_product.mpr ⟨hp₁S, hp₂S⟩) (sub_pos.mpr h))) hgt.ne
    rw [mkTaggedPt_lt_iff]
    rcases (mkTaggedPt_lt_iff _ _ _ _ _ _).mp hc₁₂ with hm | ⟨hm, hi | ⟨hi, hr⟩⟩
    · left; have hm' : (m₁ : ℕ) + 1 ≤ (m₂ : ℕ) := Nat.cast_lt.mp hm
      exact lt_of_le_of_lt (hq₁_mem.2.1.2.2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast hm') h2pos.le) hT.le)) hq₂_mem.2.1.2.1
    · have hm_eq : m₁ = m₂ := Fin.ext (by exact_mod_cast hm); subst hm_eq
      rcases lt_or_eq_of_le (hq_le rfl) with hlt | heq <;>
        [exact Or.inl hlt; exact Or.inr ⟨heq, Or.inl hi⟩]
    · have hm_eq : m₁ = m₂ := Fin.ext (by exact_mod_cast hm); subst hm_eq hi
      rcases lt_or_eq_of_le (hq_le rfl) with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, Or.inr ⟨rfl, ?_⟩⟩
        have hr' : (r₁ : ℕ) + 1 ≤ (r₂ : ℕ) := Nat.cast_lt.mp hr
        exact lt_of_le_of_lt (hq₁_mem.2.2.2.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast hr') h2pos.le) hM.le)) hq₂_mem.2.2.1
  have htofin : L₁.toFinset = L₂.toFinset := by
    ext p; simp only [L₂, List.mem_toFinset, hmem_iff, Finset.mem_sort (· ≤ ·)]
  exact ((List.perm_of_nodup_nodup_toFinset_eq hpair₁.nodup
      (Finset.sort_nodup S (· ≤ ·)) htofin).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (hpair₁.imp fun h ↦ h.le) ((Finset.sortedLT_sort S).pairwise.imp fun h ↦ h.le)).symm

lemma measurable_dyadicCellFold {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (T M : ℝ) (proj : Ω → CubePoissonSpace n) (hproj : Measurable proj)
    (cellFn : Ω → Fin n → ℝ → ℝ → α → α) (hcellFn : ∀ i : Fin n,
      Measurable (fun q : Ω × (ℝ × ℝ) × α ↦ cellFn q.1 i q.2.1.1 q.2.1.2 q.2.2))
    (init : Ω → α) (hinit : Measurable init) (k : ℕ) :
    Measurable (fun ω ↦ (dyadicCells n k).foldl (fun a c ↦
      let R := cellRect T M k c.1 c.2.2
      if (((proj ω).2 c.2.1).pts ∩ R).ncard = 1 then
        cellFn ω c.2.1 (extractCoord R Prod.fst ((proj ω).2 c.2.1))
          (extractCoord R Prod.snd ((proj ω).2 c.2.1)) a else a) (init ω)) := by
  have hfold : ∀ (L : List (Fin (2 ^ k) × Fin n × Fin (2 ^ k))) (init : Ω → α),
      Measurable init → Measurable (fun ω ↦ L.foldl (fun a c ↦
        let R := cellRect T M k c.1 c.2.2
        if (((proj ω).2 c.2.1).pts ∩ R).ncard = 1 then
          cellFn ω c.2.1 (extractCoord R Prod.fst ((proj ω).2 c.2.1))
            (extractCoord R Prod.snd ((proj ω).2 c.2.1)) a else a) (init ω)) := fun L ↦ by
    induction L with
    | nil => intro init hi; simpa using hi
    | cons c L ih =>
      intro init hi; simp only [List.foldl_cons]; refine ih _ ?_
      let R := cellRect T M k c.1 c.2.2
      have hRm := measurableSet_cellRect T M k c.1 c.2.2
      have hRb := isBounded_cellRect T M k c.1 c.2.2
      have hη := (measurable_coordPoints c.2.1).comp hproj
      exact Measurable.ite (((measurable_ncard_inter_of_isBounded hRb hRm).comp hη)
        (measurableSet_singleton 1))
        ((hcellFn c.2.1).comp (measurable_id.prodMk
          ((((measurable_extractCoord hRb hRm measurable_fst).comp hη).prodMk
            ((measurable_extractCoord hRb hRm measurable_snd).comp hη)).prodMk hi))) hi
  exact hfold (dyadicCells n k) init hinit

private lemma measurable_jumpFold_pred {n : ℕ} {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (P : ℝ → ℝ → Prop) [∀ t s, Decidable (P t s)]
    (hP : MeasurableSet {q : ℝ × ℝ | P q.1 q.2}) (hx₀ : Measurable x₀)
    (hstep : Measurable (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ × α ↦
      step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦
      (((taggedJumpPoints T M p.2).filter fun q ↦ P p.1 (ofLex q).1).sort (· ≤ ·)).foldl
        (applyTaggedStep step p.2) (x₀ p.2)) := by
  by_cases hTM : 0 < T ∧ 0 < M
  · rcases hTM with ⟨hT, hM⟩
    have hcell : ∀ i : Fin n, Measurable (fun q : (ℝ × CubePoissonSpace n) × (ℝ × ℝ) × α ↦
        if P q.1.1 q.2.1.1 then step q.1.2 i q.2.1.1 q.2.1.2 q.2.2 else q.2.2) := fun i ↦
      Measurable.ite (((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_fst.comp measurable_snd))) hP)
        (hstep.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_const.prodMk
          ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
              (measurable_snd.comp measurable_snd))))))
        (measurable_snd.comp measurable_snd)
    refine measurable_of_eventually_eq_countable
      (fun k ↦ measurable_dyadicCellFold T M Prod.snd measurable_snd
        (fun q i s z a ↦ if P q.1 s then step q.2 i s z a else a) hcell
        (fun p ↦ x₀ p.2) (hx₀.comp measurable_snd) k) fun ⟨t, ω⟩ ↦ ?_
    obtain ⟨K, hK⟩ := dyadicCells_sort_eq hT hM ω
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [sort_filter_eq_filter_sort, foldl_filter_eq, hK k hk,
      ← foldl_filterMap_eq (dyadicCells n k) (pickFullCell T M ω k) _ (x₀ ω)]
    congr 1; ext a c; dsimp only [pickFullCell]
    by_cases hcard : ((ω.2 c.2.1).pts ∩ cellRect T M k c.1 c.2.2).ncard = 1
    · simp only [hcard, ↓reduceIte, applyTaggedStep_def, fst_ofLex_mkTaggedPt,
        coord_ofLex_mkTaggedPt, height_ofLex_mkTaggedPt]; rfl
    · simp only [hcard, ↓reduceIte]
  · have hno : ¬ 0 < T ∨ ¬ 0 < M := not_and_or.mp hTM
    rw [show (fun p : ℝ × CubePoissonSpace n ↦
        (((taggedJumpPoints T M p.2).filter fun q ↦ P p.1 (ofLex q).1).sort (· ≤ ·)).foldl
          (applyTaggedStep step p.2) (x₀ p.2)) = fun p ↦ x₀ p.2 from by
      ext ⟨t, ω⟩
      rw [Finset.filter_eq_empty_iff.mpr fun q hq _ ↦ by
          have hm := (mem_taggedJumpPoints T M ω _ _ _).mp (mkTaggedPt_ofLex q ▸ hq)
          rcases hno with hT | hM <;> [exact hT (hm.2.1.1.trans hm.2.1.2);
            exact hM (hm.2.2.1.trans_le hm.2.2.2)],
        Finset.sort_empty, List.foldl_nil]]
    exact hx₀.comp measurable_snd

lemma measurable_jumpFoldLt {n : ℕ} {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α) (hx₀ : Measurable x₀)
    (hstep : Measurable (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ × α ↦
      step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦ jumpFoldLt T M x₀ step p.1 p.2) := by
  simpa [jumpFoldLt_def] using measurable_jumpFold_pred T M x₀ step (fun t s ↦ s < t)
    (measurableSet_lt measurable_snd measurable_fst) hx₀ hstep

lemma measurable_jumpFoldLe {n : ℕ} {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α) (hx₀ : Measurable x₀)
    (hstep : Measurable (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ × α ↦
      step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦ jumpFoldLe T M x₀ step p.1 p.2) := by
  simpa [jumpFoldLe_def] using measurable_jumpFold_pred T M x₀ step (fun t s ↦ s ≤ t)
    (measurableSet_le measurable_snd measurable_fst) hx₀ hstep

/-- Restrict a Poisson point configuration `ω` to points in `(−∞, t] × (0, M]`. -/
def restrictToTime {n : ℕ} (t M : ℝ) (ω : CubePoissonSpace n) : CubePoissonSpace n :=
  (ω.1, fun j ↦ (ω.2 j).window (Set.Iic t ×ˢ Set.Ioc 0 M))

/-- Definitional unfolding of `restrictToTime`. -/
lemma restrictToTime_def {n : ℕ} (t M : ℝ) (ω : CubePoissonSpace n) :
    restrictToTime t M ω = (ω.1, fun j ↦ (ω.2 j).window (Set.Iic t ×ˢ Set.Ioc 0 M)) := rfl

private lemma restrictToTime_insertPt_eq {n : ℕ} {a s M : ℝ} (has : a < s) (i : Fin n) (z : ℝ)
    (ω : CubePoissonSpace n) :
    restrictToTime a M (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) =
      restrictToTime a M ω := by
  ext1
  · rfl
  · funext j; by_cases hji : j = i
    · subst hji; simp only [restrictToTime, Function.update_self]; ext ⟨s', z'⟩
      simp only [PointConfig.pts_window, PointConfig.pts_insertPt, Set.mem_inter_iff,
        Set.mem_insert_iff, Set.mem_prod, Set.mem_Iic]
      exact ⟨fun ⟨h1, h2⟩ ↦
          ⟨h1.resolve_left (fun h ↦ by
            rcases Prod.ext_iff.mp h with ⟨rfl, _⟩; exact (has.trans_le h2.1).false), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
    · simp only [restrictToTime, Function.update_of_ne hji]

private lemma revFiltration_le_comap_restrictToTime (n : ℕ) (M t : ℝ) :
    revFiltration n M t ≤ MeasurableSpace.comap (restrictToTime t M) inferInstance := by
  rw [revFiltration_apply, revSigma_def]
  refine sup_le ?_ (iSup_le fun i ↦ ?_)
  · exact (measurable_fst.comp (comap_measurable (restrictToTime t M))).comap_le
  · exact (((measurable_pi_apply i).comp measurable_snd).comp
      (comap_measurable (restrictToTime t M))).comap_le

lemma measurable_restrictToTime_revFiltration (n : ℕ) (M t : ℝ) :
    Measurable[revFiltration n M t] (restrictToTime t M) := by
  let : MeasurableSpace (CubePoissonSpace n) := revFiltration n M t
  exact (measurable_initConfig_revFiltration n M t).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_window_revFiltration n M t j)

lemma mem_of_revFiltration_insertPt {n : ℕ} {a s M : ℝ} (has : a < s)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M a] A)
    (i : Fin n) (z : ℝ) (ω : CubePoissonSpace n) :
    (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ∈ A ↔ ω ∈ A := by
  obtain ⟨B, _, rfl⟩ := revFiltration_le_comap_restrictToTime n M a A hA
  change restrictToTime a M (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ∈ B ↔
    restrictToTime a M ω ∈ B
  rw [restrictToTime_insertPt_eq has i z ω]

lemma jumpFoldLe_restrictToTime_eq {n : ℕ} {α : Type*} (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α) {r t : ℝ} (hrt : r ≤ t)
    (ω : CubePoissonSpace n) (hx₀_res : x₀ (restrictToTime t M ω) = x₀ ω)
    (hstep_res : ∀ j s' z' y, s' ≤ r →
      step (restrictToTime t M ω) j s' z' y = step ω j s' z' y) :
    jumpFoldLe T M x₀ step r (restrictToTime t M ω) = jumpFoldLe T M x₀ step r ω := by
  have hfilter : ((taggedJumpPoints T M (restrictToTime t M ω)).filter fun p ↦ (ofLex p).1 ≤ r) =
      ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ r) := by
    ext p; obtain ⟨s', j, z', rfl⟩ : ∃ s' j z', p = mkTaggedPt s' j z' :=
      ⟨_, _, _, (mkTaggedPt_ofLex p).symm⟩
    simp only [Finset.mem_filter, mem_taggedJumpPoints, restrictToTime, PointConfig.pts_window,
      fst_ofLex_mkTaggedPt, Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic]
    refine ⟨fun ⟨⟨⟨hmem, _⟩, hs, hz⟩, hsr⟩ ↦ ⟨⟨hmem, hs, hz⟩, hsr⟩,
      fun ⟨⟨hmem, hs, hz⟩, hsr⟩ ↦ ⟨⟨⟨hmem, hsr.trans hrt, hz⟩, hs, hz⟩, hsr⟩⟩
  have hfold : ∀ (L : List (TaggedJumpPt n)) (a : α), (∀ p ∈ L, (ofLex p).1 ≤ r) →
      L.foldl (applyTaggedStep step (restrictToTime t M ω)) a =
        L.foldl (applyTaggedStep step ω) a := fun L ↦ by
    induction L with
    | nil => intro _ _; rfl
    | cons p L ih =>
      intro a hp; simp only [List.foldl_cons, applyTaggedStep_def]
      rw [hstep_res _ _ _ _ (hp p List.mem_cons_self)]
      exact ih _ fun q hq ↦ hp q (List.mem_cons_of_mem p hq)
  rw [jumpFoldLe_def, jumpFoldLe_def, hfilter, hx₀_res]
  exact hfold _ (x₀ ω) fun p hp ↦
    (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2

lemma measurable_jumpFoldLe_revFiltration {n : ℕ} {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α) {t : ℝ} (hx₀_meas : Measurable x₀)
    (hstep_meas : Measurable (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ × α ↦
      step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hx₀_res : ∀ ω, x₀ (restrictToTime t M ω) = x₀ ω)
    (hstep_res : ∀ ω j s' z' y, s' ≤ t → step (restrictToTime t M ω) j s' z' y = step ω j s' z' y) :
    @Measurable (CubePoissonSpace n) α (revFiltration n M t) _ (jumpFoldLe T M x₀ step t) := by
  have heq : jumpFoldLe T M x₀ step t = (jumpFoldLe T M x₀ step t) ∘ restrictToTime t M :=
    funext fun ω ↦ (jumpFoldLe_restrictToTime_eq T M x₀ step le_rfl ω
      (hx₀_res ω) (hstep_res ω)).symm
  rw [heq]
  exact ((measurable_jumpFoldLe T M x₀ step hx₀_meas hstep_meas).comp
    (measurable_const.prodMk measurable_id)).comp
    (measurable_restrictToTime_revFiltration n M t)

end JumpFoldMeasurable

end Papers.arxiv_2608_15515
