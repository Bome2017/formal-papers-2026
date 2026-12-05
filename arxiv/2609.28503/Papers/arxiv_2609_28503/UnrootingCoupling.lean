module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2609_28503.PalmEnsemble

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Unrooting Coupling and Palm-to-Ordered Jacobian

Formalizes the Palm-to-labeled Jacobian and factors $N(N-1)!$ (`main.tex` lines 131–135) and
the finite-volume unrooting coupling $(U_N, q^{(N)}, \xi_N)$ with moment/tail/MGF transfer
(`main.tex` lines 631–656) for `arXiv:2609.28503v1`, under standard Lean axioms.
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators CompactlySupported ENNReal Topology
namespace Papers.arxiv_2609_28503

/-! ### 1. Uniform Index and Phase Measures -/

/-- Uniform probability measure on `Fin N` (when `1 ≤ N`). -/
def uniformFinN (N : ℕ) : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • Measure.count
theorem uniformFinN_def (N : ℕ) : uniformFinN N = (N : ℝ≥0∞)⁻¹ • Measure.count := by rfl
@[simp] theorem uniformFinN_singleton {N : ℕ} (k : Fin N) : uniformFinN N {k} = (N : ℝ≥0∞)⁻¹ := by
  rw [uniformFinN_def, smul_apply, smul_eq_mul, Measure.count_singleton' (.singleton k), mul_one]
theorem isProbabilityMeasure_uniformFinN {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (uniformFinN N) := ⟨by
  simp [uniformFinN_def, ENat.card_eq_coe_fintype_card,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)]⟩
theorem lintegral_uniformFinN (N : ℕ) (f : Fin N → ℝ≥0∞) :
    ∫⁻ k, f k ∂(uniformFinN N) = (N : ℝ≥0∞)⁻¹ * ∑ k : Fin N, f k := by
  rw [uniformFinN_def, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
theorem measurePreserving_perm_uniformFinN (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving σ (uniformFinN N) (uniformFinN N) := ⟨measurable_of_countable _, by
  ext s _; simp only [Measure.map_apply (measurable_of_countable _) .of_discrete, uniformFinN_def,
    smul_apply, smul_eq_mul, Measure.count_apply .of_discrete, show σ ⁻¹' s = σ.symm '' s from
    (σ.symm.image_eq_preimage_symm s).symm, σ.symm.injective.encard_image]⟩

/-- Uniform probability measure on `[0, 1)`. -/
def uniformUnit : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
theorem uniformUnit_def : uniformUnit = volume.restrict (Ico (0 : ℝ) 1) := by rfl
theorem isProbabilityMeasure_uniformUnit : IsProbabilityMeasure uniformUnit :=
  ⟨by rw [uniformUnit_def, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]; simp⟩
theorem ae_mem_Ico_uniformUnit : ∀ᵐ u ∂uniformUnit, u ∈ Ico (0 : ℝ) 1 :=
  uniformUnit_def ▸ ae_restrict_mem measurableSet_Ico

/-- Uniform probability measure on `[0, N)` (when `1 ≤ N`). -/
def uniformCircle (N : ℕ) : Measure ℝ := (N : ℝ≥0∞)⁻¹ • volume.restrict (Ico (0 : ℝ) (N : ℝ))
theorem uniformCircle_def (N : ℕ) :
    uniformCircle N = (N : ℝ≥0∞)⁻¹ • volume.restrict (Ico (0 : ℝ) (N : ℝ)) := by rfl
theorem isProbabilityMeasure_uniformCircle {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (uniformCircle N) := ⟨by rw [uniformCircle_def, smul_apply,
  smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_natCast,
  ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)]⟩
theorem ae_mem_Ico_uniformCircle (N : ℕ) : ∀ᵐ t ∂(uniformCircle N), t ∈ Ico (0 : ℝ) (N : ℝ) := by
  rw [uniformCircle_def, ae_iff, smul_apply, Measure.restrict_apply' measurableSet_Ico,
    show {a : ℝ | a ∉ Ico (0 : ℝ) (N : ℝ)} ∩ Ico (0 : ℝ) (N : ℝ) = ∅ from by ext; simp]; simp

theorem measurePreserving_wrapN_sub_uniformFinN_prod_uniformUnit {N : ℕ} (hN : 1 ≤ N) :
    MeasurePreserving (fun p : Fin N × ℝ ↦ wrapN N (p.2 - (p.1 : ℝ)))
      ((uniformFinN N).prod uniformUnit) (uniformCircle N) := by
  have : NeZero N := ⟨by omega⟩; have := isProbabilityMeasure_uniformUnit
  let f : Fin N × ℝ → ℝ := fun p ↦ wrapN N (p.2 - p.1)
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hwrap (k : Fin N) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
      wrapN N (u - k.1) = u + ((-k : Fin N).1 : ℝ) := by
    rw [Fin.val_neg]; split_ifs with hk0
    · simp [hk0, wrapN_eq_self hN ⟨hu.1, hu.2.trans_le (by exact_mod_cast hN)⟩]
    · have : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have : ((N - k.1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : N - k.1 + 1 ≤ N)
      rw [← wrapN_add_intCast hN _ 1, show u - k.1 + (1 : ℤ) * N = u + ((N - k.1 : ℕ) : ℝ) by
        rw [Nat.cast_sub k.2.le]; push_cast; ring, wrapN_eq_self hN ⟨by linarith [hu.1],
        by linarith [hu.2]⟩]
  refine ⟨hm, ?_⟩; ext s hs; rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs),
    lintegral_uniformFinN]; let I (r : Fin N) : Set ℝ := Ico (r.1 : ℝ) (r.1 + 1)
  have hpiece (k : Fin N) : uniformUnit (Prod.mk k ⁻¹' (f ⁻¹' s)) = volume (s ∩ I (-k)) := by
    rw [uniformUnit_def, Measure.restrict_apply (measurable_prodMk_left (hm hs)), show
      Prod.mk k ⁻¹' (f ⁻¹' s) ∩ Ico 0 1 = (· + ((-k : Fin N).1 : ℝ)) ⁻¹' (s ∩ I (-k)) from by
      ext u; exact ⟨fun ⟨h1, hu⟩ ↦ ⟨by simpa [f, hwrap k hu] using h1, by linarith [hu.1],
        by linarith [hu.2]⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨by simpa [f, hwrap k ⟨by linarith, by linarith⟩]
        using h1, ⟨by linarith, by linarith⟩⟩⟩]
    exact (measurePreserving_add_right volume _).measure_preimage
      (hs.inter measurableSet_Ico).nullMeasurableSet
  have hdisj : Pairwise fun a b ↦ Disjoint (s ∩ I a) (s ∩ I b) := fun a b hne ↦
    Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ hne <| Fin.ext <| Nat.le_antisymm
      (Nat.lt_succ_iff.mp (by exact_mod_cast ha.1.trans_lt hb.2))
      (Nat.lt_succ_iff.mp (by exact_mod_cast hb.1.trans_lt ha.2))
  simp_rw [hpiece]; rw [Fintype.sum_equiv (Equiv.neg (Fin N)) (fun x ↦ volume (s ∩ I (-x)))
    (fun r ↦ volume (s ∩ I r)) fun _ ↦ rfl, ← (measure_iUnion hdisj fun _ ↦
      hs.inter measurableSet_Ico).trans (tsum_fintype _), show (⋃ r : Fin N, s ∩ I r) =
      s ∩ Ico (0 : ℝ) N from by ext x; exact ⟨fun hx ↦ let ⟨r, h1, h2, h3⟩ := mem_iUnion.mp hx
        ⟨h1, le_trans (Nat.cast_nonneg _) h2, h3.trans_le (by exact_mod_cast r.2)⟩,
      fun ⟨hx, h0, hN'⟩ ↦ mem_iUnion.mpr ⟨⟨⌊x⌋₊, (Nat.floor_lt h0).mpr (by exact_mod_cast hN')⟩,
        hx, Nat.floor_le h0, Nat.lt_floor_add_one x⟩⟩, uniformCircle_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hs]
theorem map_wrapN_sub_uniformFinN_prod_uniformUnit {N : ℕ} (hN : 1 ≤ N) :
    ((uniformFinN N).prod uniformUnit).map (fun p : Fin N × ℝ ↦ wrapN N (p.2 - (p.1 : ℝ))) =
      uniformCircle N := (measurePreserving_wrapN_sub_uniformFinN_prod_uniformUnit hN).map_eq

/-! ### 2. Palm-to-Ordered Jacobian and Pushforward Identity -/

private lemma measurable_extendGrounded {N : ℕ} (i : Fin N) :
    Measurable (fun y : Fin (N - 1) → ℝ ↦ extendGrounded y i) := by
  by_cases hi : i.1 = 0 <;> [simp [extendGrounded_of_val_eq_zero _ hi];
    simpa [extendGrounded_of_val_ne_zero _ hi] using measurable_pi_apply _]

/-- Reconstruct an ordered tuple in `[0, N)^N` from `y : Fin (N - 1) → ℝ` and phase `t`. -/
def palmToOrderedBox (N : ℕ) (y : Fin (N - 1) → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun r ↦ wrapN N (extendGrounded y r + t)
theorem palmToOrderedBox_def (N : ℕ) (y : Fin (N - 1) → ℝ) (t : ℝ) :
    palmToOrderedBox N y t = fun r ↦ wrapN N (extendGrounded y r + t) := by rfl
@[simp] theorem palmToOrderedBox_apply (N : ℕ) (y : Fin (N - 1) → ℝ) (t : ℝ) (r : Fin N) :
    palmToOrderedBox N y t r = wrapN N (extendGrounded y r + t) := by rfl
theorem palmToOrderedBox_mem_circleBox {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (t : ℝ) :
    palmToOrderedBox N y t ∈ circleBox N := mem_circleBox.mpr fun _ ↦ wrapN_mem_Ico hN _
@[fun_prop] theorem measurable_palmToOrderedBox (N : ℕ) :
    Measurable (fun p : (Fin (N - 1) → ℝ) × ℝ ↦ palmToOrderedBox N p.1 p.2) :=
  measurable_pi_iff.mpr fun r ↦ (measurable_wrapN N).comp
    (((measurable_extendGrounded r).comp measurable_fst).add measurable_snd)
theorem labeledEnergy_palmToOrderedBox (a : ℝ) (N : ℕ) (y : Fin (N - 1) → ℝ) (t : ℝ) :
    labeledEnergy a N (palmToOrderedBox N y t) = palmEnergy a N y := by
  rw [palmToOrderedBox_def, labeledEnergy_wrapN, labeledEnergy_add_const,
    palmEnergy_eq_labeledEnergy]

private def cubeBox (m : ℕ) : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Ico 0 ((m + 1 : ℕ) : ℝ)
private def goodBox (m : ℕ) : Set (Fin m → ℝ) :=
  (Set.univ.pi fun _ ↦ Ioo 0 ((m + 1 : ℕ) : ℝ)) ∩ {w | Pairwise fun i j ↦ w i ≠ w j}
private def chamberPiece (m : ℕ) (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) :=
  (fun w ↦ w ∘ σ) ⁻¹' anchoredChamber (m + 1)
private lemma volume_cubeBox_diff_goodBox (m : ℕ) : volume (cubeBox m \ goodBox m) = 0 := by
  let p := LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
  have hk {L : (Fin m → ℝ) →ₗ[ℝ] ℝ} (x) (hx : L x ≠ 0) : volume (L.ker : Set (Fin m → ℝ)) = 0 :=
    Measure.addHaar_submodule volume _ fun h ↦ hx (by simp [← LinearMap.mem_ker, h])
  refine measure_mono_null (t := (⋃ k, (p k).ker) ∪ ⋃ (i) (j) (_ : i ≠ j),
    ((p i - p j).ker : Set (Fin m → ℝ))) (fun w ⟨hc, hn⟩ ↦ ?_) (measure_union_null
    (measure_iUnion_null fun k ↦ hk (Pi.single k 1) (by simp [p])) (measure_iUnion_null fun i ↦
    measure_iUnion_null fun j ↦ measure_iUnion_null fun h ↦
      hk (Pi.single i 1) (by simp [p, h.symm])))
  by_contra h; simp only [mem_union, mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero, not_or, not_exists] at h
  exact hn ⟨fun k _ ↦ ⟨lt_of_le_of_ne (hc k (mem_univ k)).1 (Ne.symm (h.1 k)),
    (hc k (mem_univ k)).2⟩, h.2⟩
private lemma mem_chamberPiece_iff (m : ℕ) (σ : Equiv.Perm (Fin m)) (w : Fin m → ℝ) :
    w ∈ chamberPiece m σ ↔ w ∈ goodBox m ∧ StrictMono (w ∘ σ) := by
  have h0 (z : Fin m → ℝ) : extendGrounded (N := m + 1) z 0 = 0 :=
    extendGrounded_of_val_eq_zero _ rfl
  have hs (z : Fin m → ℝ) (k : Fin m) : extendGrounded (N := m + 1) z k.succ = z k :=
    extendGrounded_of_val_ne_zero _ (Nat.succ_ne_zero _)
  rw [chamberPiece, mem_preimage, anchoredChamber_def]
  refine ⟨fun ⟨hsm, hlt⟩ ↦ ⟨⟨fun j _ ↦ ⟨by simpa [h0, hs] using hsm (σ.symm j).succ_pos,
    by simpa [hs] using hlt (σ.symm j).succ⟩, fun _ _ hij h ↦ hij (σ.symm.injective
    (Fin.succ_injective _ (hsm.injective (by simpa [hs] using h))))⟩, fun _ _ h ↦ by
    simpa [hs] using hsm (Fin.succ_lt_succ_iff.mpr h)⟩,
    fun ⟨⟨hIoo, _⟩, hw⟩ ↦ ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases Fin.eq_zero_or_eq_succ i.castSucc with hi | ⟨j, hj⟩
    · simpa [hi, h0, hs] using (hIoo (σ i) (mem_univ _)).1
    · rw [hj, hs, hs]; exact hw (Fin.lt_def.mpr (by simp [Fin.ext_iff] at hj; omega))
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rw [h0]; positivity
    · simpa [hs] using (hIoo (σ k) (mem_univ _)).2
private lemma pairwise_disjoint_chamberPiece (m : ℕ) :
    Pairwise fun σ₁ σ₂ ↦ Disjoint (chamberPiece m σ₁) (chamberPiece m σ₂) := fun σ₁ σ₂ hne ↦
  Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne <| by
    rw [mem_chamberPiece_iff] at hw₁ hw₂; exact Equiv.ext fun k ↦ (of_not_not fun h ↦ hw₁.1.2 h ·)
      (congrFun ((hw₁.2.range_inj_of_wellFoundedLT hw₂.2).mp
        (by rw [σ₁.surjective.range_comp, σ₂.surjective.range_comp])) k)
private lemma iUnion_chamberPiece_eq_goodBox (m : ℕ) :
    (⋃ σ : Equiv.Perm (Fin m), chamberPiece m σ) = goodBox m := by
  ext w; refine ⟨fun ⟨_, ⟨σ, rfl⟩, hw⟩ ↦ ((mem_chamberPiece_iff m σ w).mp hw).1, fun hw ↦ ?_⟩
  let e := (Finset.univ.image w).orderIsoOfFin ((Finset.card_image_of_injective _
    fun _ _ h ↦ of_not_not fun hne ↦ hw.2 hne h).trans (Finset.card_fin m))
  let f (k : Fin m) := Classical.choose (Finset.mem_image.mp (e k).2)
  have hf (k : Fin m) : w (f k) = (e k).1 :=
    (Classical.choose_spec (Finset.mem_image.mp (e k).2)).2
  exact mem_iUnion.mpr ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun _ _ h ↦
    e.injective (Subtype.ext (by rw [← hf _, ← hf _, h]))), (mem_chamberPiece_iff m _ w).mpr
    ⟨hw, fun _ _ hab ↦ by change w (f _) < w (f _); rw [hf, hf]; exact e.strictMono hab⟩⟩
private lemma measurePreserving_shear_circleBox (m : ℕ) :
    MeasurePreserving (fun x : Fin (m + 1) → ℝ ↦ (x 0, fun k : Fin m ↦ wrapN (m + 1)
      (x k.succ - x 0))) (volume.restrict (circleBox (m + 1)))
      ((volume.restrict (Ico (0 : ℝ) ((m + 1 : ℕ) : ℝ))).prod (volume.restrict (cubeBox m))) := by
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  let sI : Set ℝ := Ico 0 ((m + 1 : ℕ) : ℝ)
  let S : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ) := fun p ↦ (p.1, fun k ↦ wrapN (m + 1) (p.2 k - p.1))
  have he₀ (x : Fin (m + 1) → ℝ) : e₀ x = (x 0, fun k : Fin m ↦ x k.succ) := by
    ext <;> simp [e₀, MeasurableEquiv.piFinSuccAbove_apply]; rfl
  have hres := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).restrict_preimage
    (measurableSet_Ico.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) :
      MeasurableSet (sI ×ˢ cubeBox m))
  rw [show e₀ ⁻¹' (sI ×ˢ cubeBox m) = circleBox (m + 1) from by ext x; simp only [mem_preimage,
    mem_prod, mem_circleBox, cubeBox, mem_univ_pi, sI, mem_Ico, he₀]; exact
    (Fin.forall_fin_succ (P := fun i ↦ 0 ≤ x i ∧ x i < ((m + 1 : ℕ) : ℝ))).symm,
    Measure.volume_eq_prod, ← Measure.prod_restrict] at hres
  have hmS : Measurable S := by fun_prop
  have hS : MeasurePreserving S ((volume.restrict sI).prod (volume.restrict (cubeBox m)))
      ((volume.restrict sI).prod (volume.restrict (cubeBox m))) := ⟨hmS, by
    ext A hA; rw [Measure.map_apply hmS hA, Measure.prod_apply (hmS hA), Measure.prod_apply hA]
    refine lintegral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    rw [show Prod.mk t ⁻¹' (S ⁻¹' A) = (fun z (k : Fin m) ↦ wrapN (m + 1) (z k + (-t))) ⁻¹'
      (Prod.mk t ⁻¹' A) from by ext z; simp [S, sub_eq_add_neg]]
    exact ((Measure.restrict_pi_pi (fun _ : Fin m ↦ (volume : Measure ℝ)) _).symm ▸
      measurePreserving_pi _ _ fun _ ↦ measurePreserving_wrapN_add (Nat.succ_pos m) (-t)
      ).measure_preimage (measurable_prodMk_left hA).nullMeasurableSet⟩
  exact (show (fun x : Fin (m + 1) → ℝ ↦ (x 0, fun k : Fin m ↦ wrapN (m + 1) (x k.succ - x 0)))
    = S ∘ e₀ from by ext x <;> simp [S, he₀ x]) ▸ hS.comp hres
private lemma lintegral_circleBox_eq_mul_anchoredChamber {N : ℕ} (hN : 1 ≤ N)
    {H : (Fin N → ℝ) → ℝ≥0∞} (hH : Measurable H)
    (hH_perm : ∀ σ : Equiv.Perm (Fin N), ∀ x, H (x ∘ σ) = H x) :
    ∫⁻ x in circleBox N, H x = (N : ℝ≥0∞) * ((Nat.factorial (N - 1) : ℕ) : ℝ≥0∞) *
      ∫⁻ p : (Fin (N - 1) → ℝ) × ℝ, H (palmToOrderedBox N p.1 p.2)
        ∂((volume.restrict (anchoredChamber N)).prod (uniformCircle N)) := by
  rcases N with _ | m; · omega
  have hΦ := measurePreserving_shear_circleBox m
  let A : Set (Fin m → ℝ) := anchoredChamber (m + 1)
  have hA_ms := measurableSet_anchoredChamber hN
  let F : (Fin m → ℝ) → ℝ → ℝ≥0∞ := fun y t ↦ H (palmToOrderedBox (m + 1) y t)
  have hm_F : Measurable fun p : (Fin m → ℝ) × ℝ ↦ F p.1 p.2 :=
    hH.comp (measurable_palmToOrderedBox (m + 1))
  have hshear_id {x : Fin (m + 1) → ℝ} (hx : x ∈ circleBox (m + 1)) :
      palmToOrderedBox (m + 1) (fun k : Fin m ↦ wrapN (m + 1) (x k.succ - x 0)) (x 0) = x := by
    rw [mem_circleBox] at hx; ext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨k, rfl⟩
    · simp [extendGrounded_of_val_eq_zero _ (Fin.val_zero _), wrapN_eq_self hN (hx 0)]
    · change wrapN (m + 1) (wrapN (m + 1) (x k.succ - x 0) + x 0) = x k.succ
      rw [add_comm _ (x 0), wrapN_add_wrapN hN, add_sub_cancel, wrapN_eq_self hN (hx k.succ)]
  have h_in (t : ℝ) :
      ∫⁻ w in cubeBox m, F w t = ((m.factorial : ℕ) : ℝ≥0∞) * ∫⁻ y in A, F y t := by
    rw [Measure.restrict_congr_set (ae_eq_set.mpr ⟨volume_cubeBox_diff_goodBox m,
      measure_mono_null (sdiff_eq_empty.mpr (show goodBox m ⊆ cubeBox m from fun _ hw k _ ↦
        Ioo_subset_Ico_self (hw.1 k (mem_univ k))) ▸ Subset.rfl) measure_empty⟩),
      ← iUnion_chamberPiece_eq_goodBox m, lintegral_iUnion (s := chamberPiece m) (fun σ ↦
        hA_ms.preimage (continuous_pi fun k ↦ continuous_apply (σ k)).measurable)
        (pairwise_disjoint_chamberPiece m), tsum_fintype]
    have hterm (σ : Equiv.Perm (Fin m)) : ∫⁻ w in chamberPiece m σ, F w t = ∫⁻ y in A, F y t := by
      let π : Equiv.Perm (Fin (m + 1)) := ⟨Fin.cases 0 (fun k ↦ (σ k).succ), Fin.cases 0
        (fun k ↦ (σ.symm k).succ), fun i ↦ by rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨_, rfl⟩
        <;> simp, fun i ↦ by rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨_, rfl⟩ <;> simp⟩
      have hmp := (volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
        (MeasurePreserving.id volume)).restrict_preimage hA_ms
      have hF_t : Measurable fun y ↦ F y t := hm_F.comp (measurable_id.prodMk measurable_const)
      rw [← lintegral_congr fun w ↦ show F (w ∘ σ) t = F w t from by dsimp [F]; rw [show
        palmToOrderedBox (m + 1) (w ∘ σ) t = (palmToOrderedBox (m + 1) w t) ∘ π from by
          ext r; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨k, rfl⟩ <;> simp [π,
            extendGrounded_of_val_eq_zero _ (Fin.val_zero _), extendGrounded_of_val_ne_zero],
        hH_perm], ← hmp.map_eq, lintegral_map hF_t hmp.measurable]; rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have := isProbabilityMeasure_uniformCircle hN
  have hm_Fs : Measurable fun p : ℝ × (Fin m → ℝ) ↦ F p.2 p.1 := hm_F.comp measurable_swap
  rw [← setLIntegral_congr_fun (measurableSet_circleBox (m + 1)) fun x hx ↦
    congrArg H (hshear_id hx), ← lintegral_map hm_Fs hΦ.measurable, hΦ.map_eq,
    lintegral_prod _ hm_Fs.aemeasurable]; simp_rw [h_in]
  rw [lintegral_const_mul _ hm_Fs.lintegral_prod_right', show
    volume.restrict (Ico (0 : ℝ) ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ≥0∞) • uniformCircle (m + 1)
    from by rw [uniformCircle_def, smul_smul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr
      (by omega)) (ENNReal.natCast_ne_top _), one_smul], lintegral_smul_measure, smul_eq_mul,
    ← lintegral_prod_symm _ hm_F.aemeasurable]
  dsimp only [F, A]; rw [show (m + 1 - 1).factorial = m.factorial from rfl, ← mul_assoc,
    mul_comm ((m.factorial : ℕ) : ℝ≥0∞)]; rfl
theorem labeledPartitionFn_eq_mul_palmPartitionFn {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ}
    (hN : 1 ≤ N) : labeledPartitionFn a β N =
      (N : ℝ) * ((Nat.factorial (N - 1) : ℕ) : ℝ) * palmPartitionFn a β N := by
  have := isProbabilityMeasure_uniformCircle hN
  have hmstr := lintegral_circleBox_eq_mul_anchoredChamber hN
    (H := fun x ↦ ENNReal.ofReal (Real.exp (-β * labeledEnergy a N x))) (by fun_prop)
    fun σ x ↦ by rw [labeledEnergy_perm]
  simp_rw [labeledEnergy_palmToOrderedBox] at hmstr
  rw [lintegral_prod _ (by fun_prop : Measurable fun p : (Fin (N - 1) → ℝ) × ℝ ↦
    ENNReal.ofReal (Real.exp (-β * palmEnergy a N p.1))).aemeasurable] at hmstr
  simp_rw [lintegral_const, measure_univ, mul_one] at hmstr
  have hb : IntegrableOn (fun x ↦ Real.exp (-β * labeledEnergy a N x)) (circleBox N) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_labeledEnergy ha0 _))
      ).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc) |>.mono_set
      (circleBox_def _ ▸ Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self)
  have hp : IntegrableOn (fun y ↦ Real.exp (-β * palmEnergy a N y)) (anchoredChamber N) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_palmEnergy ha0 _))
      ).continuousOn.integrableOn_compact (isCompact_closure_anchoredChamber hN) |>.mono_set
      subset_closure
  rw [← ofReal_integral_eq_lintegral_ofReal hb (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← labeledPartitionFn_def, ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ ↦
      (Real.exp_pos _).le), ← palmPartitionFn_def, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_natCast (Nat.factorial (N - 1)), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hmstr
  exact (ENNReal.ofReal_eq_ofReal_iff (labeledPartitionFn_pos ha0 β hN).le
    (mul_nonneg (by positivity) (palmPartitionFn_pos ha0 β hN).le)).mp hmstr
private lemma measurable_periodicLift_palmToOrderedBox {N : ℕ} (hN : 1 ≤ N) :
    Measurable fun p : (Fin (N - 1) → ℝ) × ℝ ↦ periodicLift N (palmToOrderedBox N p.1 p.2) :=
  (measurable_periodicLift hN).comp (measurable_palmToOrderedBox N)
theorem map_periodicLift_palmToOrderedBox {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ((palmLaw a β N).prod (uniformCircle N)).map
        (fun p ↦ periodicLift N (palmToOrderedBox N p.1 p.2)) = periodicEnsembleLaw a β N := by
  classical
  have := isProbabilityMeasure_uniformCircle hN
  have hZP := palmPartitionFn_pos ha0 β hN
  ext s hs; rw [Measure.map_apply (measurable_periodicLift_palmToOrderedBox hN) hs,
    periodicEnsembleLaw_def, Measure.map_apply (measurable_periodicLift hN) hs,
    ← lintegral_indicator_one ((measurable_periodicLift_palmToOrderedBox hN) hs),
    ← lintegral_indicator_one ((measurable_periodicLift hN) hs)]
  let g : (Fin N → ℝ) → ℝ≥0∞ := (periodicLift N ⁻¹' s).indicator 1
  let wP (y : Fin (N - 1) → ℝ) :=
    ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / palmPartitionFn a β N)
  let G : (Fin (N - 1) → ℝ) × ℝ → ℝ≥0∞ := fun p ↦ g (palmToOrderedBox N p.1 p.2)
  have hg : Measurable g := measurable_const.indicator ((measurable_periodicLift hN) hs)
  have hG : Measurable G := hg.comp (measurable_palmToOrderedBox N)
  have hfac (y : Fin (N - 1) → ℝ) : ((N : ℝ≥0∞) * ((Nat.factorial (N - 1) : ℕ) : ℝ≥0∞)) *
      ENNReal.ofReal (Real.exp (-β * palmEnergy a N y) / labeledPartitionFn a β N) = wP y := by
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_natCast (Nat.factorial (N - 1)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      labeledPartitionFn_eq_mul_palmPartitionFn ha0 β hN]; congr 1
    field_simp [(by positivity : (0 : ℝ) < N * ((Nat.factorial (N - 1) : ℕ) : ℝ)).ne', hZP.ne']
  symm; change ∫⁻ x, g x ∂(labeledEnsembleLaw a β N) = ∫⁻ p, G p ∂((palmLaw a β N).prod _)
  rw [labeledEnsembleLaw_def, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    lintegral_circleBox_eq_mul_anchoredChamber hN (H := (fun x ↦ ENNReal.ofReal
      (Real.exp (-β * labeledEnergy a N x) / labeledPartitionFn a β N)) * g)
      (by fun_prop : Measurable _) fun σ x ↦ by simp [g, Set.indicator_apply,
        periodicLift_perm, labeledEnergy_perm],
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.natCast_ne_top _)), lintegral_congr fun p ↦ show _ = wP p.1 * G p by
      rw [Pi.mul_apply]; dsimp [G]; rw [labeledEnergy_palmToOrderedBox, ← mul_assoc, hfac],
    lintegral_prod _ (by fun_prop : Measurable fun p : (Fin (N - 1) → ℝ) × ℝ ↦
      wP p.1 * G p).aemeasurable, lintegral_prod G hG.aemeasurable, palmLaw_def,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG.lintegral_prod_right']
  refine setLIntegral_congr_fun (measurableSet_anchoredChamber hN) fun y _ ↦ ?_; dsimp only
  rw [Pi.mul_apply, lintegral_const_mul (f := fun z ↦ G (y, z)) _
    (hG.comp (measurable_const.prodMk measurable_id))]
theorem lintegral_periodicEnsembleLaw_eq_palmLaw_prod_uniformCircle {a : ℝ} (ha0 : 0 < a)
    (β : ℝ) {N : ℕ} (hN : 1 ≤ N) {F : CountingMeasure ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂(periodicEnsembleLaw a β N) = ∫⁻ p, F (periodicLift N (palmToOrderedBox N p.1 p.2))
        ∂((palmLaw a β N).prod (uniformCircle N)) := by
  rw [← map_periodicLift_palmToOrderedBox ha0 β hN,
    lintegral_map hF (measurable_periodicLift_palmToOrderedBox hN)]
theorem integral_periodicEnsembleLaw_eq_palmLaw_prod_uniformCircle {a : ℝ} (ha0 : 0 < a)
    (β : ℝ) {N : ℕ} (hN : 1 ≤ N) {F : CountingMeasure ℝ → ℝ}
    (hF : AEStronglyMeasurable F (periodicEnsembleLaw a β N)) :
    ∫ ξ, F ξ ∂(periodicEnsembleLaw a β N) = ∫ p, F (periodicLift N (palmToOrderedBox N p.1 p.2))
        ∂((palmLaw a β N).prod (uniformCircle N)) := by
  rw [← map_periodicLift_palmToOrderedBox ha0 β hN] at hF ⊢
  exact integral_map (measurable_periodicLift_palmToOrderedBox hN).aemeasurable hF

/-! ### 3. Periodic Palm Extension and Unrooting Coupling -/

/-- Index bound `(j % N).toNat < N` for `1 ≤ N` and `j : ℤ`. -/
theorem int_emod_toNat_lt {N : ℕ} (hN : 1 ≤ N) (j : ℤ) : (j % (N : ℤ)).toNat < N :=
  (Int.toNat_lt (Int.emod_nonneg j (by omega))).mpr (Int.emod_lt_of_pos j (by omega))
private lemma int_eq_emod_add_ediv_mul {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    k = ((k % (N : ℤ)).toNat : ℤ) + (k / (N : ℤ)) * (N : ℤ) := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), mul_comm, Int.emod_add_mul_ediv]

/-- $N$-periodic extension of anchored coordinates `y : Fin (N - 1) → ℝ`. -/
def periodicPalmPos (N : ℕ) (y : Fin (N - 1) → ℝ) (j : ℤ) : ℝ := if hN : 0 < N then
  extendGrounded y ⟨(j % (N : ℤ)).toNat, int_emod_toNat_lt hN j⟩ + ((j / (N : ℤ) : ℤ) : ℝ) * N
  else 0
theorem periodicPalmPos_def (N : ℕ) (y : Fin (N - 1) → ℝ) (j : ℤ) : periodicPalmPos N y j =
    if hN : 0 < N then extendGrounded y ⟨(j % (N : ℤ)).toNat, int_emod_toNat_lt hN j⟩ +
      ((j / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) else 0 := by rfl
theorem periodicPalmPos_natCast {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (i : Fin N) :
    periodicPalmPos N y (i.1 : ℤ) = extendGrounded y i := by
  have h2 : (i.1 : ℤ) < N := by exact_mod_cast i.2
  simp [periodicPalmPos_def, show 0 < N from hN, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
    h2, Int.emod_eq_of_lt (Int.natCast_nonneg _) h2]
@[simp] theorem periodicPalmPos_zero {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) :
    periodicPalmPos N y 0 = 0 := by
  simpa using (periodicPalmPos_natCast hN y ⟨0, hN⟩).trans (extendGrounded_zero hN y)
theorem periodicPalmPos_add_intCast_mul {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (j m : ℤ) :
    periodicPalmPos N y (j + m * (N : ℤ)) = periodicPalmPos N y j + (m : ℝ) * (N : ℝ) := by
  simp only [periodicPalmPos_def, show 0 < N from hN, ↓reduceDIte, Int.add_mul_emod_self_right,
    Int.add_mul_ediv_right j m (by omega : (N : ℤ) ≠ 0), Int.cast_add]; ring
theorem periodicPalmPos_add_natCast {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (j : ℤ) :
    periodicPalmPos N y (j + (N : ℤ)) = periodicPalmPos N y j + (N : ℝ) := by
  simpa using periodicPalmPos_add_intCast_mul hN y j 1
theorem periodicPalmPos_add_one_sub {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (j : ℤ) :
    periodicPalmPos N y (j + 1) - periodicPalmPos N y j =
      cyclicGap N y ⟨(j % (N : ℤ)).toNat, int_emod_toNat_lt hN j⟩ := by
  let r := (j % (N : ℤ)).toNat; have hr := int_emod_toNat_lt hN j
  conv_lhs => rw [int_eq_emod_add_ediv_mul hN j, add_right_comm ((j % (N : ℤ)).toNat : ℤ) _ 1,
    periodicPalmPos_add_intCast_mul hN, periodicPalmPos_add_intCast_mul hN]
  rw [add_sub_add_right_eq_sub, periodicPalmPos_natCast hN y ⟨r, hr⟩, cyclicGap_def]
  dsimp only; split_ifs with hr1
  · rw [← periodicPalmPos_natCast hN y ⟨r + 1, hr1⟩]; rfl
  · rw [show (r : ℤ) + 1 = ((⟨0, hN⟩ : Fin N).1 : ℤ) + (1 : ℤ) * N by dsimp; omega,
      periodicPalmPos_add_intCast_mul hN, periodicPalmPos_natCast hN, extendGrounded_zero hN]
    simp [r]
theorem strictMono_periodicPalmPos {N : ℕ} (hN : 1 ≤ N) {y : Fin (N - 1) → ℝ}
    (hy : y ∈ anchoredChamber N) : StrictMono (periodicPalmPos N y) :=
  strictMono_int_of_lt_succ fun j ↦ sub_pos.mp <| (periodicPalmPos_add_one_sub hN y j).symm ▸
    (mem_anchoredChamber_iff_cyclicGap_pos hN).mp hy _
@[fun_prop] theorem measurable_periodicPalmPos (N : ℕ) (j : ℤ) :
    Measurable (fun y : Fin (N - 1) → ℝ ↦ periodicPalmPos N y j) := by
  by_cases hN : 0 < N <;> simp only [periodicPalmPos_def, hN, ↓reduceDIte]
  exacts [(measurable_extendGrounded _).add measurable_const, measurable_const]

/-- $N$-periodic anchored displacement sequence $p_j = Y_j - j$ (`main.tex` line 632). -/
def periodicPalmDisp (N : ℕ) (y : Fin (N - 1) → ℝ) (j : ℤ) : ℝ := periodicPalmPos N y j - (j : ℝ)
theorem periodicPalmDisp_def (N : ℕ) (y : Fin (N - 1) → ℝ) (j : ℤ) :
    periodicPalmDisp N y j = periodicPalmPos N y j - (j : ℝ) := by rfl
theorem periodicPalmDisp_natCast {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (i : Fin N) :
    periodicPalmDisp N y (i.1 : ℤ) = extendGrounded y i - (i.1 : ℝ) := by
  rw [periodicPalmDisp_def, periodicPalmPos_natCast hN y i]; simp
@[simp] theorem periodicPalmDisp_zero {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) :
    periodicPalmDisp N y 0 = 0 := by simp [periodicPalmDisp_def, periodicPalmPos_zero hN]
theorem periodicPalmDisp_add_intCast_mul {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (j m : ℤ) :
    periodicPalmDisp N y (j + m * (N : ℤ)) = periodicPalmDisp N y j := by
  simp [periodicPalmDisp_def, periodicPalmPos_add_intCast_mul hN]
theorem periodicPalmDisp_add_natCast {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (j : ℤ) :
    periodicPalmDisp N y (j + (N : ℤ)) = periodicPalmDisp N y j := by
  simpa using periodicPalmDisp_add_intCast_mul hN y j 1
theorem periodicPalmDisp_eq_emod {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (j : ℤ) :
    periodicPalmDisp N y j = extendGrounded y ⟨(j % (N : ℤ)).toNat, int_emod_toNat_lt hN j⟩ -
      ((j % (N : ℤ)).toNat : ℝ) := by
  conv_lhs => rw [int_eq_emod_add_ediv_mul hN j, periodicPalmDisp_add_intCast_mul hN,
    periodicPalmDisp_natCast hN y ⟨(j % (N : ℤ)).toNat, int_emod_toNat_lt hN j⟩]
theorem one_add_periodicPalmDisp_add_one_sub {N : ℕ} (hN : 1 ≤ N) (y : Fin (N - 1) → ℝ) (j : ℤ) :
    1 + periodicPalmDisp N y (j + 1) - periodicPalmDisp N y j =
      cyclicGap N y ⟨(j % (N : ℤ)).toNat, int_emod_toNat_lt hN j⟩ := by
  simp only [periodicPalmDisp_def]; push_cast; linarith [periodicPalmPos_add_one_sub hN y j]
@[fun_prop] theorem measurable_periodicPalmDisp (N : ℕ) (j : ℤ) :
    Measurable (fun y : Fin (N - 1) → ℝ ↦ periodicPalmDisp N y j) :=
  (measurable_periodicPalmPos N j).sub measurable_const

/-- Joint unrooting coupling law `(palmLaw a β N).prod ((uniformFinN N).prod uniformUnit)`. -/
def unrootingLaw (a β : ℝ) (N : ℕ) : Measure ((Fin (N - 1) → ℝ) × Fin N × ℝ) :=
  (palmLaw a β N).prod ((uniformFinN N).prod uniformUnit)
theorem unrootingLaw_def (a β : ℝ) (N : ℕ) :
    unrootingLaw a β N = (palmLaw a β N).prod ((uniformFinN N).prod uniformUnit) := by rfl
private lemma isProbUnrooting {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (palmLaw a β N) ∧ IsProbabilityMeasure (uniformFinN N) ∧
      IsProbabilityMeasure uniformUnit :=
  ⟨isProbabilityMeasure_palmLaw ha0 β hN, isProbabilityMeasure_uniformFinN hN,
    isProbabilityMeasure_uniformUnit⟩
theorem isProbabilityMeasure_unrootingLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (unrootingLaw a β N) :=
  have ⟨_, _, _⟩ := isProbUnrooting ha0 β hN; unrootingLaw_def a β N ▸ inferInstance

/-- Unrooted uniform lattice phase $U_N \in [0, 1)$. -/
def unrootedPhase {N : ℕ} (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) : ℝ := ω.2.2
theorem unrootedPhase_def {N : ℕ} (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) :
    unrootedPhase (N := N) ω = ω.2.2 := by rfl
@[fun_prop] theorem measurable_unrootedPhase (N : ℕ) : Measurable (unrootedPhase (N := N)) :=
  measurable_snd.comp measurable_snd
theorem map_unrootedPhase_unrootingLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (unrootingLaw a β N).map (unrootedPhase (N := N)) = uniformUnit := by
  have ⟨_, _, _⟩ := isProbUnrooting ha0 β hN
  exact unrootingLaw_def a β N ▸ (measurePreserving_snd.comp measurePreserving_snd).map_eq
theorem ae_mem_Ico_unrootedPhase {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂(unrootingLaw a β N), unrootedPhase (N := N) ω ∈ Ico (0 : ℝ) 1 :=
  ae_of_ae_map (measurable_unrootedPhase N).aemeasurable
    (map_unrootedPhase_unrootingLaw ha0 β hN ▸ ae_mem_Ico_uniformUnit)

/-- Unrooted displacement field $q_j^{(N)} = p_{j + J}$ (`main.tex` line 635). -/
def unrootedDisp (N : ℕ) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (j : ℤ) : ℝ :=
  periodicPalmDisp N ω.1 (j + (ω.2.1.1 : ℤ))
theorem unrootedDisp_def (N : ℕ) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (j : ℤ) :
    unrootedDisp N ω j = periodicPalmDisp N ω.1 (j + (ω.2.1.1 : ℤ)) := by rfl
theorem unrootedDisp_add_intCast_mul {N : ℕ} (hN : 1 ≤ N) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ)
    (j m : ℤ) : unrootedDisp N ω (j + m * (N : ℤ)) = unrootedDisp N ω j := by
  rw [unrootedDisp_def, unrootedDisp_def, add_right_comm]
  exact periodicPalmDisp_add_intCast_mul hN ω.1 (j + (ω.2.1.1 : ℤ)) m
theorem unrootedDisp_add_natCast {N : ℕ} (hN : 1 ≤ N) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ)
    (j : ℤ) : unrootedDisp N ω (j + (N : ℤ)) = unrootedDisp N ω j := by
  simpa using unrootedDisp_add_intCast_mul hN ω j 1
@[fun_prop] theorem measurable_unrootedDisp_eval (N : ℕ) (j : ℤ) :
    Measurable (fun ω : (Fin (N - 1) → ℝ) × Fin N × ℝ ↦ unrootedDisp N ω j) := by
  rw [show (fun ω ↦ unrootedDisp N ω j) = (fun p : (Fin (N - 1) → ℝ) × Fin N ↦
    periodicPalmDisp N p.1 (j + (p.2.1 : ℤ))) ∘ fun ω ↦ (ω.1, ω.2.1) from funext fun ω ↦
    unrootedDisp_def N ω j]
  exact (measurable_from_prod_countable_left fun k ↦ measurable_periodicPalmDisp N
    (j + (k.1 : ℤ))).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
@[fun_prop] theorem measurable_unrootedDisp (N : ℕ) : Measurable (unrootedDisp N) :=
  measurable_pi_iff.mpr fun j ↦ measurable_unrootedDisp_eval N j

/-- Unrooted particle positions $y_j^{(N)} = j + U_N + q_j^{(N)}$ (`main.tex` line 640). -/
def unrootedPos (N : ℕ) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (j : ℤ) : ℝ :=
  (j : ℝ) + unrootedPhase ω + unrootedDisp N ω j
theorem unrootedPos_def (N : ℕ) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (j : ℤ) :
    unrootedPos N ω j = (j : ℝ) + unrootedPhase ω + unrootedDisp N ω j := by rfl
theorem unrootedPos_eq_periodicPalmPos (N : ℕ) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (j : ℤ) :
    unrootedPos N ω j = periodicPalmPos N ω.1 (j + (ω.2.1.1 : ℤ)) + unrootedPhase ω -
      (ω.2.1.1 : ℝ) := by
  rw [unrootedPos_def, unrootedDisp_def, periodicPalmDisp_def]; push_cast; ring
theorem unrootedPos_add_intCast_mul {N : ℕ} (hN : 1 ≤ N) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ)
    (j m : ℤ) : unrootedPos N ω (j + m * (N : ℤ)) = unrootedPos N ω j + (m : ℝ) * (N : ℝ) := by
  rw [unrootedPos_def, unrootedPos_def, unrootedDisp_add_intCast_mul hN]; push_cast; ring
theorem unrootedPos_add_natCast {N : ℕ} (hN : 1 ≤ N) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ)
    (j : ℤ) : unrootedPos N ω (j + (N : ℤ)) = unrootedPos N ω j + (N : ℝ) := by
  simpa using unrootedPos_add_intCast_mul hN ω j 1
theorem one_add_unrootedDisp_add_one_sub {N : ℕ} (hN : 1 ≤ N)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (j : ℤ) :
    1 + unrootedDisp N ω (j + 1) - unrootedDisp N ω j =
      cyclicGap N ω.1 ⟨((j + (ω.2.1.1 : ℤ)) % (N : ℤ)).toNat, int_emod_toNat_lt hN _⟩ := by
  simpa [unrootedDisp_def, add_right_comm] using one_add_periodicPalmDisp_add_one_sub hN ω.1 _
theorem unrootedPos_add_one_sub {N : ℕ} (hN : 1 ≤ N) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (j : ℤ) :
    unrootedPos N ω (j + 1) - unrootedPos N ω j =
      cyclicGap N ω.1 ⟨((j + (ω.2.1.1 : ℤ)) % (N : ℤ)).toNat, int_emod_toNat_lt hN _⟩ := by
  simp [unrootedPos_def, ← one_add_unrootedDisp_add_one_sub hN ω j]; ring
@[fun_prop] theorem measurable_unrootedPos_eval (N : ℕ) (j : ℤ) :
    Measurable (fun ω : (Fin (N - 1) → ℝ) × Fin N × ℝ ↦ unrootedPos N ω j) :=
  (measurable_const.add (measurable_unrootedPhase N)).add (measurable_unrootedDisp_eval N j)
@[fun_prop] theorem measurable_unrootedPos (N : ℕ) : Measurable (unrootedPos N) :=
  measurable_pi_iff.mpr fun j ↦ measurable_unrootedPos_eval N j

/-- Unrooted periodic counting measure $\xi_N = \sum_j \delta_{y_j^{(N)}}$ (`main.tex` 646). -/
def unrootedMeasure (N : ℕ) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) : CountingMeasure ℝ :=
  periodicLift N (fun r ↦ wrapN N (extendGrounded ω.1 r + wrapN N (ω.2.2 - (ω.2.1.1 : ℝ))))
theorem unrootedMeasure_def (N : ℕ) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) :
    unrootedMeasure N ω = periodicLift N (fun r ↦
      wrapN N (extendGrounded ω.1 r + wrapN N (ω.2.2 - (ω.2.1.1 : ℝ)))) := by rfl
theorem unrootedMeasure_eq_periodicLift_palmToOrderedBox (N : ℕ)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) : unrootedMeasure N ω =
      periodicLift N (palmToOrderedBox N ω.1 (wrapN N (ω.2.2 - (ω.2.1.1 : ℝ)))) := by rfl
theorem unrootedMeasure_eq_periodicLift_add_const {N : ℕ} (hN : 1 ≤ N)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) : unrootedMeasure N ω =
      periodicLift N (fun r ↦ extendGrounded ω.1 r + (ω.2.2 - (ω.2.1.1 : ℝ))) := by
  rw [unrootedMeasure_def]; simp_rw [wrapN_add_wrapN hN]; exact periodicLift_wrapN hN _
@[fun_prop] theorem measurable_unrootedMeasure {N : ℕ} (hN : 1 ≤ N) :
    Measurable (unrootedMeasure N) :=
  (measurable_periodicLift_palmToOrderedBox hN).comp (by fun_prop :
    Measurable fun ω : (Fin (N - 1) → ℝ) × Fin N × ℝ ↦ (ω.1, wrapN N (ω.2.2 - (ω.2.1.1 : ℝ))))
theorem map_unrootedMeasure_unrootingLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (unrootingLaw a β N).map (unrootedMeasure N) = periodicEnsembleLaw a β N := by
  have ⟨_, _, _⟩ := isProbUnrooting ha0 β hN
  have hmp : MeasurePreserving
      (fun ω : (Fin (N - 1) → ℝ) × Fin N × ℝ ↦ (ω.1, wrapN N (ω.2.2 - (ω.2.1.1 : ℝ))))
      (unrootingLaw a β N) ((palmLaw a β N).prod (uniformCircle N)) := unrootingLaw_def a β N ▸
    (MeasurePreserving.id _).prod (measurePreserving_wrapN_sub_uniformFinN_prod_uniformUnit hN)
  rw [show unrootedMeasure N = (fun p : (Fin (N - 1) → ℝ) × ℝ ↦ periodicLift N
      (palmToOrderedBox N p.1 p.2)) ∘ fun ω ↦ (ω.1, wrapN N (ω.2.2 - (ω.2.1.1 : ℝ))) from rfl,
    ← Measure.map_map (measurable_periodicLift_palmToOrderedBox hN) hmp.measurable, hmp.map_eq,
    map_periodicLift_palmToOrderedBox ha0 β hN]
theorem lintegral_unrootedMeasure_apply {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ ω, (unrootedMeasure N ω : Measure ℝ) s ∂(unrootingLaw a β N) = volume s := by
  rw [← lintegral_map (f := fun μ : CountingMeasure ℝ ↦ (μ : Measure ℝ) s)
    ((Measure.measurable_coe hs).comp CountingMeasure.measurable_toMeasure)
    (measurable_unrootedMeasure hN), map_unrootedMeasure_unrootingLaw ha0 β hN,
    ← Measure.bind_apply hs CountingMeasure.measurable_toMeasure.aemeasurable,
    bind_periodicEnsembleLaw_eq_volume ha0 β hN]

private def intDivModEquiv {N : ℕ} (hN : 1 ≤ N) : ℤ ≃ Fin N × ℤ where
  toFun k := (⟨(k % (N : ℤ)).toNat, int_emod_toNat_lt hN k⟩, k / (N : ℤ))
  invFun p := (p.1.1 : ℤ) + p.2 * (N : ℤ)
  left_inv k := (int_eq_emod_add_ediv_mul hN k).symm
  right_inv p := by
    have h1 : (0 : ℤ) ≤ p.1.1 := Int.natCast_nonneg _
    have h2 : (p.1.1 : ℤ) < N := by exact_mod_cast p.1.2
    ext <;> simp [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _
      (by omega : (N : ℤ) ≠ 0), Int.emod_eq_of_lt h1 h2, Int.ediv_eq_zero_of_lt h1 h2]
private lemma unrootedPos_eq_intDivMod {N : ℕ} (hN : 1 ≤ N) (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ)
    (j : ℤ) : let p := ((Equiv.addRight (ω.2.1.1 : ℤ)).trans (intDivModEquiv hN)) j
    unrootedPos N ω j =
      extendGrounded ω.1 p.1 + (ω.2.2 - (ω.2.1.1 : ℝ)) + (p.2 : ℝ) * (N : ℝ) := by
  simp [unrootedPos_eq_periodicPalmPos, unrootedPhase_def, periodicPalmPos_def,
    show 0 < N from hN, intDivModEquiv]; ring
theorem unrootedMeasure_toMeasure_eq_sum_dirac {N : ℕ} (hN : 1 ≤ N)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) : (unrootedMeasure N ω : Measure ℝ) =
      Measure.sum fun j : ℤ ↦ Measure.dirac (unrootedPos N ω j) := by
  ext s hs; rw [unrootedMeasure_eq_periodicLift_add_const hN ω, periodicLift_toMeasure hN,
    sum_apply, Measure.sum_apply _ hs]; simp_rw [Measure.sum_apply _ hs]
  let e := (Equiv.addRight (ω.2.1.1 : ℤ)).trans (intDivModEquiv hN)
  rw [← (Equiv.tsum_eq e (fun p : Fin N × ℤ ↦ Measure.dirac (extendGrounded ω.1 p.1 + (ω.2.2 -
    (ω.2.1.1 : ℝ)) + (p.2 : ℝ) * (N : ℝ)) s)).symm.trans (tsum_congr fun j ↦ by
    rw [unrootedPos_eq_intDivMod hN ω j]), tsum_prod', tsum_fintype]

theorem finite_unrootedPos_mem_Ioo {N : ℕ} (hN : 1 ≤ N)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (R : ℝ) :
    ({j : ℤ | unrootedPos N ω j ∈ Ioo (-R) R}).Finite := by
  let x (r : Fin N) := extendGrounded ω.1 r + (ω.2.2 - (ω.2.1.1 : ℝ))
  let B := ((∑ r : Fin N, |x r|) + R) / (N : ℝ); let K : ℤ := ⌈B⌉ + 1
  let e := (Equiv.addRight (ω.2.1.1 : ℤ)).trans (intDivModEquiv hN)
  refine ((Finset.univ ×ˢ Finset.Icc (-K) K).finite_toSet.preimage e.injective.injOn).subset
    fun j hj ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ?_⟩
  have hNpos : (0 : ℝ) < N := by positivity
  have hx := Finset.single_le_sum (f := fun r ↦ |x r|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ (e j).1)
  have h1 : |((e j).2 : ℝ)| < B := (lt_div_iff₀ hNpos).mpr <| by
    have := abs_sub_abs_le_abs_sub (((e j).2 : ℝ) * (N : ℝ)) (-x (e j).1)
    rw [show ((e j).2 : ℝ) * (N : ℝ) - -x (e j).1 = unrootedPos N ω j by
      linarith [unrootedPos_eq_intDivMod hN ω j], abs_neg, abs_mul, abs_of_pos hNpos] at this
    have := abs_lt.mpr (mem_Ioo.mp hj); linarith
  have hK : B < (K : ℝ) := by dsimp [K]; push_cast; linarith [Int.le_ceil B]
  have h2 := abs_lt.mp (lt_trans h1 hK)
  exact ⟨by exact_mod_cast h2.1.le, by exact_mod_cast h2.2.le⟩
theorem summable_comp_unrootedPos_cc {N : ℕ} (hN : 1 ≤ N)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (f : C_c(ℝ, ℝ)) :
    Summable fun j : ℤ ↦ f (unrootedPos N ω j) := by
  obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isBounded.subset_ball (0 : ℝ)
  have hfin := finite_unrootedPos_mem_Ioo hN ω R₀
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hj <| hfin.mem_toFinset.mpr <|
      abs_lt.mp (by simpa [dist_zero_right] using hR₀ hm)
theorem integral_unrootedMeasure_cc {N : ℕ} (hN : 1 ≤ N)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) (f : C_c(ℝ, ℝ)) :
    ∫ x, f x ∂(unrootedMeasure N ω : Measure ℝ) = ∑' j : ℤ, f (unrootedPos N ω j) := by
  simpa [unrootedMeasure_toMeasure_eq_sum_dirac hN ω] using integral_sum_dirac
    (c := fun _ ↦ (1 : ℝ≥0∞)) (x := unrootedPos N ω) (f := (f : ℝ → ℝ)) fun _ ↦ by simp
theorem unrootedMeasure_apply_eq_tsum {N : ℕ} (hN : 1 ≤ N)
    (ω : (Fin (N - 1) → ℝ) × Fin N × ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (unrootedMeasure N ω : Measure ℝ) s = ∑' j : ℤ, s.indicator 1 (unrootedPos N ω j) := by
  rw [unrootedMeasure_toMeasure_eq_sum_dirac hN ω, Measure.sum_apply _ hs]
  exact tsum_congr fun j ↦ Measure.dirac_apply' _ hs

theorem indepFun_unrootedPhase_unrootedDisp {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    IndepFun (unrootedPhase (N := N)) (unrootedDisp N) (unrootingLaw a β N) := by
  have ⟨_, _, _⟩ := isProbUnrooting ha0 β hN; have := isProbabilityMeasure_unrootingLaw ha0 β hN
  let q : (Fin (N - 1) → ℝ) × Fin N → ℤ → ℝ := fun yk j ↦ periodicPalmDisp N yk.1 (j + yk.2.1)
  have hq : Measurable q := measurable_pi_iff.mpr fun j ↦
    measurable_from_prod_countable_left fun k ↦ measurable_periodicPalmDisp N (j + (k.1 : ℤ))
  have hmp := measurePreserving_prodAssoc (palmLaw a β N) (uniformFinN N) uniformUnit
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_unrootedPhase N).aemeasurable
    (measurable_unrootedDisp N).aemeasurable, unrootingLaw_def, ← hmp.map_eq]
  simp only [Measure.map_map ((measurable_unrootedPhase N).prodMk (measurable_unrootedDisp N))
    hmp.measurable, Measure.map_map (measurable_unrootedPhase N) hmp.measurable,
    Measure.map_map (measurable_unrootedDisp N) hmp.measurable]
  exact (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
    (hq.comp measurable_fst).aemeasurable).mp (indepFun_prod hq measurable_id).symm

private def finIntAddEquiv {N : ℕ} (hN : 1 ≤ N) (m : ℤ) : Equiv.Perm (Fin N) where
  toFun k := ⟨((m + (k.1 : ℤ)) % (N : ℤ)).toNat, int_emod_toNat_lt hN _⟩
  invFun r := ⟨(((r.1 : ℤ) - m) % (N : ℤ)).toNat, int_emod_toNat_lt hN _⟩
  left_inv k := Fin.ext (by dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.emod_sub_emod, add_sub_cancel_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast k.2), Int.toNat_natCast])
  right_inv r := Fin.ext (by dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.add_emod_emod, add_sub_cancel,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.2), Int.toNat_natCast])
private lemma map_palmLaw_finShift {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {F : (Fin (N - 1) → ℝ) → Fin N → ℝ} (hF : ∀ i : Fin N, Measurable (fun y ↦ F y i)) :
    (unrootingLaw a β N).map (fun ω ↦ F ω.1 (finIntAddEquiv hN j ω.2.1)) =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, (palmLaw a β N).map (fun y ↦ F y i) := by
  have ⟨_, _, _⟩ := isProbUnrooting ha0 β hN
  have hg : Measurable fun p : (Fin (N - 1) → ℝ) × Fin N ↦ F p.1 p.2 :=
    measurable_from_prod_countable_left hF
  have hψ : Measurable fun ω : (Fin (N - 1) → ℝ) × Fin N × ℝ ↦ (ω.1, finIntAddEquiv hN j ω.2.1) :=
    measurable_fst.prodMk ((measurable_of_countable _).comp (measurable_fst.comp measurable_snd))
  have hmp : (unrootingLaw a β N).map (fun ω ↦ (ω.1, finIntAddEquiv hN j ω.2.1)) =
      (palmLaw a β N).prod (uniformFinN N) := unrootingLaw_def a β N ▸
    ((MeasurePreserving.id _).prod ((measurePreserving_perm_uniformFinN N _).comp
      measurePreserving_fst)).map_eq
  rw [show (fun ω : (Fin (N - 1) → ℝ) × Fin N × ℝ ↦ F ω.1 (finIntAddEquiv hN j ω.2.1)) =
    (fun p : (Fin (N - 1) → ℝ) × Fin N ↦ F p.1 p.2) ∘ fun ω ↦ (ω.1, finIntAddEquiv hN j ω.2.1)
    from rfl, ← Measure.map_map hg hψ, hmp]
  ext s hs; rw [Measure.map_apply hg hs, Measure.prod_apply_symm (hg hs), lintegral_uniformFinN,
    smul_apply, smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (Measure.map_apply (hF i) hs).symm
theorem map_shift_unrootedDisp_unrootingLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (m : ℤ) : (unrootingLaw a β N).map (fun ω j ↦ unrootedDisp N ω (j + m)) =
      (unrootingLaw a β N).map (unrootedDisp N) := by
  have ⟨_, _, _⟩ := isProbUnrooting ha0 β hN; let σ := finIntAddEquiv hN m
  have hT_mp : MeasurePreserving (fun ω : (Fin (N - 1) → ℝ) × Fin N × ℝ ↦ (ω.1, σ ω.2.1, ω.2.2))
      (unrootingLaw a β N) (unrootingLaw a β N) := unrootingLaw_def a β N ▸
    (MeasurePreserving.id _).prod ((measurePreserving_perm_uniformFinN N σ).prod (.id _))
  rw [show (fun ω j ↦ unrootedDisp N ω (j + m)) = (unrootedDisp N) ∘ fun ω ↦
    (ω.1, σ ω.2.1, ω.2.2) from by
      ext ω j; rw [Function.comp_apply, unrootedDisp_def, unrootedDisp_def, show j + m +
        (ω.2.1.1 : ℤ) = j + ((σ ω.2.1).1 : ℤ) + ((m + (ω.2.1.1 : ℤ)) / (N : ℤ)) * (N : ℤ) by
        change _ = j + (((m + ω.2.1.1) % (N : ℤ)).toNat : ℤ) + _
        linarith [int_eq_emod_add_ediv_mul hN (m + (ω.2.1.1 : ℤ))],
        periodicPalmDisp_add_intCast_mul hN],
    ← Measure.map_map (measurable_unrootedDisp N) hT_mp.measurable, hT_mp.map_eq]
theorem identDistrib_shift_unrootedDisp {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (m : ℤ) : IdentDistrib (fun ω j ↦ unrootedDisp N ω (j + m)) (unrootedDisp N)
      (unrootingLaw a β N) (unrootingLaw a β N) :=
  ⟨(measurable_pi_iff.mpr fun j ↦ measurable_unrootedDisp_eval N (j + m)).aemeasurable,
    (measurable_unrootedDisp N).aemeasurable, map_shift_unrootedDisp_unrootingLaw ha0 β hN m⟩

private lemma map_cyclicGap_eq_map_cyclicGap_zero {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (r : Fin N) : (palmLaw a β N).map (fun y ↦ cyclicGap N y r) =
      (palmLaw a β N).map (fun y ↦ cyclicGap N y ⟨0, hN⟩) := by
  have hnat (d : ℕ) : (palmLaw a β N).map (fun y ↦ cyclicGap N y ⟨d % N, Nat.mod_lt _ hN⟩) =
      (palmLaw a β N).map (fun y ↦ cyclicGap N y ⟨0, hN⟩) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show (fun y ↦ cyclicGap N y ⟨(d + 1) % N, Nat.mod_lt _ hN⟩) = (fun y ↦ cyclicGap N y
        ⟨d % N, Nat.mod_lt _ hN⟩) ∘ cyclicRotate N from funext fun y ↦ by simpa [Nat.add_mod]
        using (cyclicGap_cyclicRotate hN y ⟨d % N, Nat.mod_lt _ hN⟩).symm, ← Measure.map_map
        (continuous_cyclicGap N _).measurable (continuous_cyclicRotate N).measurable,
        (measurePreserving_cyclicRotate_palmLaw ha0 β hN).map_eq, ih]
  simpa [Nat.mod_eq_of_lt r.2] using hnat r.1
theorem identDistrib_unrootedGap_cyclicGap_zero {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (j : ℤ) : IdentDistrib (fun ω ↦ 1 + unrootedDisp N ω (j + 1) - unrootedDisp N ω j)
      (fun y ↦ cyclicGap N y ⟨0, hN⟩) (unrootingLaw a β N) (palmLaw a β N) := by
  refine ⟨by fun_prop, (continuous_cyclicGap N ⟨0, hN⟩).measurable.aemeasurable, ?_⟩
  rw [show (fun ω ↦ 1 + unrootedDisp N ω (j + 1) - unrootedDisp N ω j) = fun ω ↦
    cyclicGap N ω.1 (finIntAddEquiv hN j ω.2.1) from funext fun ω ↦
    one_add_unrootedDisp_add_one_sub hN ω j, map_palmLaw_finShift ha0 β hN j fun i ↦
    (continuous_cyclicGap N i).measurable]
  simp [map_cyclicGap_eq_map_cyclicGap_zero ha0 β hN, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)]

private lemma ae_mem_anchoredChamber_palmLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ y ∂(palmLaw a β N), y ∈ anchoredChamber N := by
  rw [palmLaw_def, ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem (measurableSet_anchoredChamber hN)] with y hy _; exact hy
theorem ae_mem_anchoredChamber_unrootingLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂(unrootingLaw a β N), ω.1 ∈ anchoredChamber N :=
  have ⟨_, _, _⟩ := isProbUnrooting ha0 β hN
  ae_of_ae_map measurable_fst.aemeasurable <| by
    simpa [unrootingLaw_def] using ae_mem_anchoredChamber_palmLaw ha0 β hN
theorem strictMono_unrootedPos_of_mem {N : ℕ} (hN : 1 ≤ N) {ω : (Fin (N - 1) → ℝ) × Fin N × ℝ}
    (hω : ω.1 ∈ anchoredChamber N) : StrictMono (unrootedPos N ω) :=
  strictMono_int_of_lt_succ fun j ↦ sub_pos.mp <| (unrootedPos_add_one_sub hN ω j).symm ▸
    (mem_anchoredChamber_iff_cyclicGap_pos hN).mp hω _
theorem ae_strictMono_unrootedPos {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂(unrootingLaw a β N), StrictMono (unrootedPos N ω) :=
  (ae_mem_anchoredChamber_unrootingLaw ha0 β hN).mono fun _ ↦ strictMono_unrootedPos_of_mem hN
theorem ae_pos_unrootedGap {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂(unrootingLaw a β N),
      ∀ j : ℤ, 0 < 1 + unrootedDisp N ω (j + 1) - unrootedDisp N ω j :=
  (ae_mem_anchoredChamber_unrootingLaw ha0 β hN).mono fun ω hω j ↦
    one_add_unrootedDisp_add_one_sub hN ω j ▸ (mem_anchoredChamber_iff_cyclicGap_pos hN).mp hω _

/-! ### 4. Moment, Tail, and MGF Transfer by Averaging Over $J$ -/

private lemma measurable_extendGrounded_sub {N : ℕ} (i : Fin N) :
    Measurable (fun y : Fin (N - 1) → ℝ ↦ extendGrounded y i - (i.1 : ℝ)) :=
  (measurable_extendGrounded i).sub measurable_const
private lemma finN_avg_le {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ) {C : ℝ}
    (hbd : ∀ i : Fin N, f i ≤ C) : (N : ℝ)⁻¹ * ∑ i : Fin N, f i ≤ C := by
  simpa [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)] using
    mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul Finset.univ f C fun i _ ↦ hbd i)
      (inv_nonneg.mpr (Nat.cast_nonneg N))

theorem map_unrootedDisp_eval_unrootingLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (j : ℤ) : (unrootingLaw a β N).map (fun ω ↦ unrootedDisp N ω j) =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N,
        (palmLaw a β N).map (fun y ↦ extendGrounded y i - (i.1 : ℝ)) := by
  rw [show (fun ω ↦ unrootedDisp N ω j) = fun ω ↦ extendGrounded ω.1 (finIntAddEquiv hN j ω.2.1) -
    ((finIntAddEquiv hN j ω.2.1).1 : ℝ) from funext fun ω ↦ by
      rw [unrootedDisp_def, periodicPalmDisp_eq_emod hN]; rfl,
    map_palmLaw_finShift ha0 β hN j measurable_extendGrounded_sub]
theorem lintegral_comp_unrootedDisp {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ ω, φ (unrootedDisp N ω j) ∂(unrootingLaw a β N) =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ∫⁻ y, φ (extendGrounded y i - (i.1 : ℝ)) ∂(palmLaw a β N) := by
  have hmap := map_unrootedDisp_eval_unrootingLaw ha0 β hN j; rw [← Measure.sum_fintype] at hmap
  rw [← lintegral_map hφ (measurable_unrootedDisp_eval N j), hmap, lintegral_smul_measure,
    lintegral_sum_measure, tsum_fintype, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ lintegral_map hφ (measurable_extendGrounded_sub i)
theorem lintegral_comp_unrootedDisp_le {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {C : ℝ≥0∞}
    (hbd : ∀ i : Fin N, ∫⁻ y, φ (extendGrounded y i - (i.1 : ℝ)) ∂(palmLaw a β N) ≤ C) :
    ∫⁻ ω, φ (unrootedDisp N ω j) ∂(unrootingLaw a β N) ≤ C := by
  rw [lintegral_comp_unrootedDisp ha0 β hN j hφ]
  simpa [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top N)] using mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul Finset.univ _ C fun i _ ↦ hbd i) (zero_le : 0 ≤ (N : ℝ≥0∞)⁻¹)
private lemma integrable_sum_map_extendGrounded (a β : ℝ) {N : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hint : ∀ i : Fin N,
      Integrable (fun y ↦ φ (extendGrounded y i - (i.1 : ℝ))) (palmLaw a β N)) :
    Integrable φ (Measure.sum fun i : Fin N ↦
      (palmLaw a β N).map (fun y ↦ extendGrounded y i - (i.1 : ℝ))) :=
  integrable_sum_measure (fun i ↦ (integrable_map_measure hφ.aestronglyMeasurable
    (measurable_extendGrounded_sub i).aemeasurable).mpr (hint i)) Summable.of_finite
theorem integrable_comp_unrootedDisp {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hint : ∀ i : Fin N,
      Integrable (fun y ↦ φ (extendGrounded y i - (i.1 : ℝ))) (palmLaw a β N)) :
    Integrable (fun ω ↦ φ (unrootedDisp N ω j)) (unrootingLaw a β N) := by
  have hmap := map_unrootedDisp_eval_unrootingLaw ha0 β hN j; rw [← Measure.sum_fintype] at hmap
  exact (integrable_map_measure hφ.aestronglyMeasurable (measurable_unrootedDisp_eval N
    j).aemeasurable).mp (hmap ▸ (integrable_sum_map_extendGrounded a β hφ hint).smul_measure
    (ENNReal.inv_lt_top.mpr (by positivity)).ne)
theorem integral_comp_unrootedDisp {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hint : ∀ i : Fin N,
      Integrable (fun y ↦ φ (extendGrounded y i - (i.1 : ℝ))) (palmLaw a β N)) :
    ∫ ω, φ (unrootedDisp N ω j) ∂(unrootingLaw a β N) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ y, φ (extendGrounded y i - (i.1 : ℝ)) ∂(palmLaw a β N) := by
  have hmap := map_unrootedDisp_eval_unrootingLaw ha0 β hN j; rw [← Measure.sum_fintype] at hmap
  rw [← integral_map (measurable_unrootedDisp_eval N j).aemeasurable hφ.aestronglyMeasurable,
    hmap, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_sum_measure (integrable_sum_map_extendGrounded a β hφ hint), tsum_fintype]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦
    integral_map (measurable_extendGrounded_sub i).aemeasurable hφ.aestronglyMeasurable
theorem integral_comp_unrootedDisp_le {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hint : ∀ i : Fin N,
      Integrable (fun y ↦ φ (extendGrounded y i - (i.1 : ℝ))) (palmLaw a β N))
    {C : ℝ} (hbd : ∀ i : Fin N, ∫ y, φ (extendGrounded y i - (i.1 : ℝ)) ∂(palmLaw a β N) ≤ C) :
    ∫ ω, φ (unrootedDisp N ω j) ∂(unrootingLaw a β N) ≤ C :=
  (integral_comp_unrootedDisp ha0 β hN j hφ hint).trans_le (finN_avg_le hN _ hbd)
theorem integrable_continuous_comp_extendGrounded {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun y ↦ φ (extendGrounded y i - (i.1 : ℝ))) (palmLaw a β N) := by
  have := isProbabilityMeasure_palmLaw ha0 β hN
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, by positivity⟩
    (hφ.norm.continuousOn : ContinuousOn (fun t ↦ ‖φ t‖) (Icc (-(N : ℝ)) (N : ℝ)))
  refine .of_bound (hφ.measurable.comp (measurable_extendGrounded_sub i)).aestronglyMeasurable
    ‖φ x₀‖ ((ae_mem_anchoredChamber_palmLaw ha0 β hN).mono fun y hy ↦ hx₀ ?_)
  have hmem := extendGrounded_mem_Icc_of_mem_closure hN (subset_closure hy) i
  exact ⟨by linarith [hmem.1, (by exact_mod_cast i.2.le : (i.1 : ℝ) ≤ N)],
    by linarith [hmem.2, (Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)]⟩
theorem integrable_continuous_comp_unrootedDisp {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (j : ℤ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun ω ↦ φ (unrootedDisp N ω j)) (unrootingLaw a β N) :=
  integrable_comp_unrootedDisp ha0 β hN j hφ.measurable fun i ↦
    integrable_continuous_comp_extendGrounded ha0 β hN i hφ
theorem measure_unrootedDisp_mem {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {s : Set ℝ} (hs : MeasurableSet s) : (unrootingLaw a β N) {ω | unrootedDisp N ω j ∈ s} =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, (palmLaw a β N) {y | extendGrounded y i - (i.1 : ℝ) ∈ s} := by
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ s) (map_unrootedDisp_eval_unrootingLaw ha0 β hN j)
  rw [Measure.map_apply (measurable_unrootedDisp_eval N j) hs, smul_apply, smul_eq_mul,
    ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype] at hmap
  exact hmap.trans (congrArg _ (Finset.sum_congr rfl fun i _ ↦
    Measure.map_apply (measurable_extendGrounded_sub i) hs))
theorem measureReal_unrootedDisp_mem_le {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {s : Set ℝ} (hs : MeasurableSet s) {C : ℝ}
    (hbd : ∀ i : Fin N, (palmLaw a β N).real {y | extendGrounded y i - (i.1 : ℝ) ∈ s} ≤ C) :
    (unrootingLaw a β N).real {ω | unrootedDisp N ω j ∈ s} ≤ C := by
  have := isProbabilityMeasure_palmLaw ha0 β hN
  rw [measureReal_def, measure_unrootedDisp_mem ha0 β hN j hs, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
  exact finN_avg_le hN _ hbd
theorem integral_sq_unrootedDisp_le {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {C : ℝ} (hbd : ∀ i : Fin N, ∫ y, (extendGrounded y i - (i.1 : ℝ)) ^ 2 ∂(palmLaw a β N) ≤ C) :
    ∫ ω, (unrootedDisp N ω j) ^ 2 ∂(unrootingLaw a β N) ≤ C :=
  integral_comp_unrootedDisp_le ha0 β hN j (by fun_prop)
    (fun i ↦ integrable_continuous_comp_extendGrounded ha0 β hN i (continuous_pow 2)) hbd
theorem measureReal_abs_unrootedDisp_gt_le {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (j : ℤ) {t C : ℝ}
    (hbd : ∀ i : Fin N, (palmLaw a β N).real {y | t < |extendGrounded y i - (i.1 : ℝ)|} ≤ C) :
    (unrootingLaw a β N).real {ω | t < |unrootedDisp N ω j|} ≤ C :=
  measureReal_unrootedDisp_mem_le ha0 β hN j
    (isOpen_lt continuous_const continuous_abs).measurableSet hbd
theorem integral_exp_abs_unrootedDisp_le {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (j : ℤ) (c : ℝ) {C : ℝ} (hbd : ∀ i : Fin N,
      ∫ y, Real.exp (c * |extendGrounded y i - (i.1 : ℝ)|) ∂(palmLaw a β N) ≤ C) :
    ∫ ω, Real.exp (c * |unrootedDisp N ω j|) ∂(unrootingLaw a β N) ≤ C :=
  integral_comp_unrootedDisp_le ha0 β hN j (φ := fun t ↦ Real.exp (c * |t|)) (by fun_prop)
    (fun i ↦ integrable_continuous_comp_extendGrounded ha0 β hN i
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))) hbd

end Papers.arxiv_2609_28503
