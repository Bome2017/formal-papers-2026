module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Auditing
   Combinatorial Randomness from Finite Transcripts", arXiv:2606.22034 (v1),
   https://arxiv.org/abs/2606.22034v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22034.NullMoments
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Controlled Alternatives: Block-Cluster, Hot-Marginal, and Serial-Stickiness

Completes the five Section 4 controlled alternatives from Faruk Alpay and Levent Sarioglu,
*"Auditing Combinatorial Randomness from Finite Transcripts"* (`arXiv:2606.22034v1`, Section 4,
lines 335–346), under standard Lean axioms: block-cluster non-uniformity, hot-marginal weighted
sampling without replacement, and the stationary serial-stickiness Markov chain. Source
discrepancies:
None.
-/

public section

namespace Papers.arxiv_2606_22034

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### 1. Block-cluster non-uniformity -/

/-- For $2 \le k$, $2 k \le m$, $k \mid m$, and $\rho > 0$, `blockClusterLaw` is non-uniform. -/
theorem blockClusterLaw_ne_uniformDrawLaw {m k : ℕ} (hk2 : 2 ≤ k) (h2km : 2 * k ≤ m)
    (hdvd : k ∣ m) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    blockClusterLaw (by omega) (by omega) hdvd ρ hρ₀.le hρ₁ ≠ uniformDrawLaw m k (by omega) := by
  let i : Fin m := ⟨0, by omega⟩; let j : Fin m := ⟨k, by omega⟩
  have hpos := pairMarginal_uniformDrawLaw_pos hk2 (by omega : k ≤ m) (a := i) (b := j)
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp [i, j] at hv; omega)
  intro heq; have hpm := congrArg (fun P ↦ pairMarginal P i j) heq
  rw [blockClusterLaw_def, pairMarginal_pmfMix,
    pairMarginal_pureBlockLaw_of_ne (by omega) (by omega) hdvd
      (by simp [i, j, Nat.div_self (by omega : 0 < k)]), mul_zero, add_zero] at hpm
  exact (mul_pos hρ₀ hpos).ne' (by linarith)

/-! ### 2. Hot-marginal alternative: sequential weighted sampling without replacement -/

private lemma sum_compl_weights_pos {m k : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (S : DrawSpace m k) (hkm : k + 1 ≤ m) : 0 < ∑ y ∈ S.1ᶜ, w y :=
  Finset.sum_pos (fun y _ ↦ hw y) <| by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, S.2]; omega

private lemma sum_subtype_notMem {m : ℕ} (A : Finset (Fin m)) (f : Fin m → ℝ) :
    ∑ x : {x : Fin m // x ∉ A}, f x.1 = ∑ y ∈ Aᶜ, f y :=
  Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_compl.mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, Finset.mem_compl.mp hy⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Conditional next-label distribution over $x \notin S$ with weights proportional to $w(x)$. -/
noncomputable def remainingWeightPMF {m k : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (S : DrawSpace m k) (hkm : k + 1 ≤ m) : PMF {x : Fin m // x ∉ S.1} :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x.1 / ∑ y ∈ S.1ᶜ, w y)) <| by
    have hpos := sum_compl_weights_pos w hw S hkm
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (hw x.1).le hpos.le),
      ← Finset.sum_div, sum_subtype_notMem, div_self hpos.ne', ENNReal.ofReal_one]

@[simp, grind =]
theorem remainingWeightPMF_apply {m k : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (S : DrawSpace m k) (hkm : k + 1 ≤ m) (x : {x : Fin m // x ∉ S.1}) :
    remainingWeightPMF w hw S hkm x = ENNReal.ofReal (w x.1 / ∑ y ∈ S.1ᶜ, w y) :=
  PMF.ofFintype_apply _ x

theorem remainingWeightPMF_apply_toReal {m k : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (S : DrawSpace m k) (hkm : k + 1 ≤ m) (x : {x : Fin m // x ∉ S.1}) :
    (remainingWeightPMF w hw S hkm x).toReal = w x.1 / ∑ y ∈ S.1ᶜ, w y := by
  rw [remainingWeightPMF_apply,
    ENNReal.toReal_ofReal (div_nonneg (hw x.1).le (sum_compl_weights_pos w hw S hkm).le)]

/-- Sequential weighted sampling without replacement from `Fin m` with positive weights `w`. -/
noncomputable def weightedDrawLaw {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    ∀ (k : ℕ), k ≤ m → PMF (DrawSpace m k)
  | 0, _ => PMF.pure ⟨∅, Finset.card_empty⟩
  | k + 1, hkm => (weightedDrawLaw w hw k (Nat.le_of_succ_le hkm)).bind fun S ↦
      (remainingWeightPMF w hw S hkm).map fun x ↦
        ⟨insert x.1 S.1, by rw [Finset.card_insert_of_notMem x.2, S.2]⟩

private def eraseDraw {m k : ℕ} (T : DrawSpace m (k + 1)) {x : Fin m} (hx : x ∈ T.1) :
    DrawSpace m k := ⟨T.1.erase x, by rw [Finset.card_erase_of_mem hx, T.2]; omega⟩

private lemma weightedDrawLaw_succ_apply_toReal {m k : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hkm : k + 1 ≤ m) (T : DrawSpace m (k + 1)) :
    (weightedDrawLaw w hw (k + 1) hkm T).toReal =
      ∑ x ∈ T.1.attach, (weightedDrawLaw w hw k (Nat.le_of_succ_le hkm) (eraseDraw T x.2)).toReal *
        (w x.1 / ∑ y ∈ (eraseDraw T x.2).1ᶜ, w y) := by
  classical
  let step : (S : DrawSpace m k) → {x : Fin m // x ∉ S.1} → DrawSpace m (k + 1) :=
    fun S x ↦ ⟨insert x.1 S.1, by rw [Finset.card_insert_of_notMem x.2, S.2]⟩
  change (((weightedDrawLaw w hw k (Nat.le_of_succ_le hkm)).bind fun S ↦
    (remainingWeightPMF w hw S hkm).map (step S)) T).toReal = _
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun S _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ S) (PMF.apply_ne_top _ T))]
  have hS : ∀ S : DrawSpace m k,
      (weightedDrawLaw w hw k (Nat.le_of_succ_le hkm) S *
        ((remainingWeightPMF w hw S hkm).map (step S)) T).toReal =
      ∑ x : Fin m, if x ∉ S.1 ∧ insert x S.1 = T.1 then
        (weightedDrawLaw w hw k (Nat.le_of_succ_le hkm) S).toReal *
          (w x / ∑ y ∈ S.1ᶜ, w y) else 0 := fun S ↦ by
    rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp), Finset.mul_sum]
    let g : Fin m → ℝ := fun x ↦ if insert x S.1 = T.1 then
      (weightedDrawLaw w hw k (Nat.le_of_succ_le hkm) S).toReal * (w x / ∑ y ∈ S.1ᶜ, w y) else 0
    trans ∑ x : {x : Fin m // x ∉ S.1}, g x.1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : insert x.1 S.1 = T.1
      · simp only [g, show T = step S x from Subtype.ext h.symm, h, ↓reduceIte,
          remainingWeightPMF_apply_toReal]
      · simp [g, h, show T ≠ step S x from fun h1 ↦ h (congrArg Subtype.val h1).symm]
    · rw [sum_subtype_notMem S.1 g,
        show ∑ y ∈ S.1ᶜ, g y = ∑ y ∈ Finset.univ.filter (fun x : Fin m ↦ x ∉ S.1), g y from
          by congr 1; ext x; simp, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx : x ∉ S.1 <;> by_cases hi : insert x S.1 = T.1 <;> simp [g, hx, hi]
  simp_rw [hS]; rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ T.1)
    (fun x _ hxT ↦ Finset.sum_eq_zero fun S _ ↦ by
      simp [show ¬ (x ∉ S.1 ∧ insert x S.1 = T.1) from
        fun ⟨_, hins⟩ ↦ hxT (hins ▸ Finset.mem_insert_self x S.1)]), ← Finset.sum_attach T.1]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_eq_single (eraseDraw T x.2) (fun S _ hSne ↦ by
      simp [show ¬ (x.1 ∉ S.1 ∧ insert x.1 S.1 = T.1) from fun ⟨hxS, hins⟩ ↦
        hSne (Subtype.ext <| (Finset.erase_insert hxS).symm.trans (by rw [hins]; rfl))])
    (fun h ↦ absurd (Finset.mem_univ _) h) |>.trans (by simp [eraseDraw, Finset.insert_erase x.2])

/-- With uniform unit weights $w \equiv 1$, `weightedDrawLaw` recovers `uniformDrawLaw`. -/
theorem weightedDrawLaw_const_one (m k : ℕ) (hkm : k ≤ m) :
    weightedDrawLaw (fun _ : Fin m ↦ (1 : ℝ)) (fun _ ↦ by norm_num) k hkm =
      uniformDrawLaw m k hkm := by
  induction k with
  | zero =>
    ext S; obtain rfl : S = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp S.2)
    simp [weightedDrawLaw, uniformDrawLaw_apply]
  | succ k ih =>
    ext S; rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ S) (PMF.apply_ne_top _ S),
      weightedDrawLaw_succ_apply_toReal, uniformDrawLaw_apply_toReal]
    rw [Finset.sum_congr rfl (fun x _ ↦ by
      rw [ih (Nat.le_of_succ_le hkm), uniformDrawLaw_apply_toReal, Finset.sum_const,
        Finset.card_compl, Fintype.card_fin, (eraseDraw S x.2).2, nsmul_eq_mul, mul_one]),
      Finset.sum_const, Finset.card_attach, S.2, nsmul_eq_mul]
    have hreal : ((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ) =
        ((m - k : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
      exact_mod_cast (by have := Nat.choose_succ_right_eq m k; linarith :
        (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k)
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_succ_le hkm)).ne',
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne',
      Nat.cast_ne_zero.mpr (by omega : m - k ≠ 0)]; linarith

/-- Every draw $S \in \Omega_{m,k}$ receives strictly positive mass under `weightedDrawLaw`. -/
theorem weightedDrawLaw_pos {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (k : ℕ)
    (hkm : k ≤ m) (S : DrawSpace m k) : 0 < (weightedDrawLaw w hw k hkm S).toReal := by
  induction k with
  | zero =>
    obtain rfl : S = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp S.2)
    simp [weightedDrawLaw]
  | succ k ih =>
    rw [weightedDrawLaw_succ_apply_toReal]
    exact Finset.sum_pos (fun x _ ↦ mul_pos (ih (Nat.le_of_succ_le hkm) (eraseDraw S x.2))
      (div_pos (hw x.1) (sum_compl_weights_pos w hw (eraseDraw S x.2) hkm)))
      (by rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.attach_eq_empty_iff,
        ← Finset.card_eq_zero, S.2]; exact Nat.succ_ne_zero k)

/-- Hot-marginal weights: $e^\gamma$ for $i < h$ and $1$ for $i \ge h$. -/
noncomputable def hotMarginalWeights (m h : ℕ) (γ : ℝ) (i : Fin m) : ℝ :=
  if i.val < h then Real.exp γ else 1

theorem hotMarginalWeights_def (m h : ℕ) (γ : ℝ) (i : Fin m) :
    hotMarginalWeights m h γ i = if i.val < h then Real.exp γ else 1 := by rfl

theorem hotMarginalWeights_pos (m h : ℕ) (γ : ℝ) (i : Fin m) :
    0 < hotMarginalWeights m h γ i := by
  rw [hotMarginalWeights_def]; split_ifs; exacts [Real.exp_pos γ, one_pos]

/-- Section 4 **hot-marginal** alternative on $\Omega_{m,k}$ tilting the first $h$ labels by
$e^\gamma$ in sequential sampling without replacement. -/
noncomputable def hotMarginalLaw (m k h : ℕ) (hkm : k ≤ m) (γ : ℝ) : PMF (DrawSpace m k) :=
  weightedDrawLaw (hotMarginalWeights m h γ) (hotMarginalWeights_pos m h γ) k hkm

theorem hotMarginalLaw_def (m k h : ℕ) (hkm : k ≤ m) (γ : ℝ) :
    hotMarginalLaw m k h hkm γ =
      weightedDrawLaw (hotMarginalWeights m h γ) (hotMarginalWeights_pos m h γ) k hkm := by rfl

/-- At tilt strength $\gamma = 0$, `hotMarginalLaw` reduces to `uniformDrawLaw`. -/
theorem hotMarginalLaw_zero (m k h : ℕ) (hkm : k ≤ m) :
    hotMarginalLaw m k h hkm 0 = uniformDrawLaw m k hkm := by
  rw [hotMarginalLaw_def]
  have hw : hotMarginalWeights m h 0 = fun _ : Fin m ↦ (1 : ℝ) := by
    ext i; simp [hotMarginalWeights_def]
  convert weightedDrawLaw_const_one m k hkm

private lemma eraseDraw_perm_swap {m k : ℕ} (σ : Equiv.Perm (Fin m)) (S : DrawSpace m (k + 1))
    {x : Fin m} (hx : x ∈ S.1) :
    eraseDraw (permDrawSpace σ S) ((mem_permDrawSpace_iff σ S (σ x)).mpr (by simpa using hx)) =
      permDrawSpace σ (eraseDraw S hx) := by
  apply Subtype.ext; ext y; simp only [eraseDraw, Finset.mem_erase, mem_permDrawSpace_iff]
  exact ⟨fun ⟨hne, hy⟩ ↦ ⟨fun h ↦ hne (by rw [← h, σ.apply_symm_apply]), hy⟩,
    fun ⟨hne, hy⟩ ↦ ⟨fun h ↦ hne (by rw [h, σ.symm_apply_apply]), hy⟩⟩

private lemma permDrawSpace_swap_eq_self {m k : ℕ} {i j : Fin m} {S : DrawSpace m k}
    (h : i ∈ S.1 ↔ j ∈ S.1) : permDrawSpace (Equiv.swap i j) S = S := by
  apply Subtype.ext; ext y; rw [mem_permDrawSpace_iff, Equiv.symm_swap]
  by_cases hyi : y = i
  · subst hyi; simp [h]
  · by_cases hyj : y = j <;> simp [hyi, hyj, h, Equiv.swap_apply_of_ne_of_ne]

private lemma sum_compl_hotMarginalWeights_le {m k h : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {i j : Fin m} (hi : i.val < h) (hj : h ≤ j.val)
    {S : DrawSpace m k} (hiS : i ∈ S.1) (hjS : j ∉ S.1) :
    ∑ y ∈ S.1ᶜ, hotMarginalWeights m h γ y ≤
      ∑ y ∈ (permDrawSpace (Equiv.swap i j) S).1ᶜ, hotMarginalWeights m h γ y := by
  have hij : i ≠ j := fun heq ↦ by rw [heq] at hi; omega
  have hic : i ∈ (permDrawSpace (Equiv.swap i j) S).1ᶜ := by
    rw [Finset.mem_compl, mem_permDrawSpace_iff, Equiv.symm_swap, Equiv.swap_apply_left]; exact hjS
  have herase : (permDrawSpace (Equiv.swap i j) S).1ᶜ.erase i = S.1ᶜ.erase j := by
    ext y; simp only [Finset.mem_erase, Finset.mem_compl, mem_permDrawSpace_iff, Equiv.symm_swap]
    by_cases hyi : y = i
    · subst hyi; simp [hij, hiS]
    · by_cases hyj : y = j <;> simp [hyi, hyj, hiS, hjS, Equiv.swap_apply_of_ne_of_ne]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_compl.mpr hjS), ← Finset.add_sum_erase _ _ hic, herase]
  linarith [show hotMarginalWeights m h γ j ≤ hotMarginalWeights m h γ i from by
    simp only [hotMarginalWeights_def, hi, ↓reduceIte, not_lt.mpr hj]; exact Real.one_le_exp hγ]

/-- For $\gamma \ge 0$, swapping a hot label $i < h$ in $S$ with a cold label $j \ge h$ outside
$S$ decreases probability mass by at least a factor of $e^\gamma$. -/
theorem exp_mul_hotMarginalLaw_swap_le {m k h : ℕ} (hkm : k ≤ m) {γ : ℝ} (hγ : 0 ≤ γ)
    {i j : Fin m} (hi : i.val < h) (hj : h ≤ j.val) {S : DrawSpace m k}
    (hiS : i ∈ S.1) (hjS : j ∉ S.1) :
    Real.exp γ * (hotMarginalLaw m k h hkm γ (permDrawSpace (Equiv.swap i j) S)).toReal ≤
      (hotMarginalLaw m k h hkm γ S).toReal := by
  induction k with
  | zero => exact absurd hiS (by rw [Finset.card_eq_zero.mp S.2]; exact Finset.notMem_empty i)
  | succ k ih =>
    let σ := Equiv.swap i j; let w := hotMarginalWeights m h γ
    have hw := hotMarginalWeights_pos m h γ
    let f : DrawSpace m k → Fin m → ℝ := fun S' z ↦
      (weightedDrawLaw w hw k (Nat.le_of_succ_le hkm) S').toReal * (w z / ∑ u ∈ S'.1ᶜ, w u)
    rw [hotMarginalLaw_def, weightedDrawLaw_succ_apply_toReal w hw hkm (permDrawSpace σ S),
      weightedDrawLaw_succ_apply_toReal w hw hkm S, Finset.mul_sum]
    have hbij : ∑ y ∈ (permDrawSpace σ S).1.attach,
        Real.exp γ * f (eraseDraw (permDrawSpace σ S) y.2) y.1 =
        ∑ x ∈ S.1.attach, Real.exp γ * f (permDrawSpace σ (eraseDraw S x.2)) (σ x.1) := by
      refine Finset.sum_bij
        (fun y _ ↦ ⟨σ y.1, by simpa [σ] using (mem_permDrawSpace_iff σ S y.1).mp y.2⟩)
        (fun _ _ ↦ Finset.mem_attach S.1 _)
        (fun _ _ _ _ heq ↦ Subtype.ext (σ.injective (congrArg Subtype.val heq)))
        (fun x _ ↦ ⟨⟨σ x.1, (mem_permDrawSpace_iff σ S (σ x.1)).mpr (by simp [σ, x.2])⟩,
          Finset.mem_attach _ _, Subtype.ext (by simp [σ])⟩) (fun y _ ↦ ?_)
      have hx : σ y.1 ∈ S.1 := by simpa [σ] using (mem_permDrawSpace_iff σ S y.1).mp y.2
      have hσy : σ (σ y.1) = y.1 := Equiv.swap_apply_self i j y.1
      rw [show eraseDraw (permDrawSpace σ S) y.2 = permDrawSpace σ (eraseDraw S hx) from by
        convert eraseDraw_perm_swap σ S hx using 1; apply Subtype.ext; dsimp [eraseDraw]; rw [hσy],
        hσy]
    change ∑ y ∈ (permDrawSpace σ S).1.attach, Real.exp γ * f (eraseDraw (permDrawSpace σ S) y.2)
      y.1 ≤ ∑ x ∈ S.1.attach, f (eraseDraw S x.2) x.1
    rw [hbij]; refine Finset.sum_le_sum fun x _ ↦ ?_
    let S' := eraseDraw S x.2; dsimp only [f]
    by_cases hxi : x.1 = i
    · rw [permDrawSpace_swap_eq_self (iff_of_false (by
          dsimp [S', eraseDraw]; rw [← hxi]; exact Finset.notMem_erase x.1 S.1)
          (fun h ↦ hjS (Finset.mem_of_mem_erase h))),
        show w x.1 = Real.exp γ from by simp [w, hotMarginalWeights_def, hxi, hi],
        show w (σ x.1) = 1 from by simp [w, σ, hotMarginalWeights_def, hxi, not_lt.mpr hj]]
      exact le_of_eq (by ring)
    · have hiS' : i ∈ S'.1 := Finset.mem_erase.mpr ⟨Ne.symm hxi, hiS⟩
      have hjS' : j ∉ S'.1 := fun h ↦ hjS (Finset.mem_of_mem_erase h)
      have hden_pos := sum_compl_weights_pos w hw S' hkm
      have hden_le := sum_compl_hotMarginalWeights_le hγ hi hj hiS' hjS'
      rw [Equiv.swap_apply_of_ne_of_ne hxi (fun (h : x.1 = j) ↦ hjS (h ▸ x.2)), ← mul_assoc]
      exact mul_le_mul (ih (Nat.le_of_succ_le hkm) hiS' hjS')
        (div_le_div_of_nonneg_left (hw x.1).le hden_pos hden_le)
        (div_nonneg (hw x.1).le (hden_pos.trans_le hden_le).le)
        (weightedDrawLaw_pos w hw k (Nat.le_of_succ_le hkm) S').le

/-- For $0 < k < m$ and $\gamma > 0$, every hot label $i < h$ has strictly larger single-coordinate
marginal than every cold label $j \ge h$ under `hotMarginalLaw`. -/
theorem singleMarginal_hotMarginalLaw_lt {m k h : ℕ} (hk : 0 < k) (hkm : k < m)
    {γ : ℝ} (hγ : 0 < γ) {i j : Fin m} (hi : i.val < h) (hj : h ≤ j.val) :
    singleMarginal (hotMarginalLaw m k h (by omega) γ) j <
      singleMarginal (hotMarginalLaw m k h (by omega) γ) i := by
  let P := hotMarginalLaw m k h (by omega) γ
  have hij : i ≠ j := fun heq ↦ by rw [heq] at hi; omega
  have hdiff : singleMarginal P i - singleMarginal P j =
      ∑ S ∈ Finset.univ.filter (fun S : DrawSpace m k ↦ i ∈ S.1 ∧ j ∉ S.1),
        ((P S).toReal - (P (permDrawSpace (Equiv.swap i j) S)).toReal) := by
    have hswap : singleMarginal P j = ∑ S : DrawSpace m k,
        if i ∈ S.1 then (P (permDrawSpace (Equiv.swap i j) S)).toReal else 0 := by
      rw [singleMarginal_eq_sum_ite, ← Equiv.sum_comp (permDrawSpace (k := k) (Equiv.swap i j))]
      exact Finset.sum_congr rfl fun S _ ↦ by simp [mem_permDrawSpace_iff]
    rw [singleMarginal_eq_sum_ite, hswap, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h1 : i ∈ S.1 <;> by_cases h2 : j ∈ S.1
    · rw [permDrawSpace_swap_eq_self (iff_of_true h1 h2)]; simp [h1, h2]
    all_goals simp [h1, h2]
  have hne : (Finset.univ.filter (fun S : DrawSpace m k ↦ i ∈ S.1 ∧ j ∉ S.1)).Nonempty := by
    let R : Finset (Fin m) := (Finset.univ.erase i).erase j
    have hcardR : R.card = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨A, hAR, hcardA⟩ := Finset.le_card_iff_exists_subset_card.mp (by omega : k - 1 ≤ R.card)
    exact ⟨⟨insert i A, by
      rw [Finset.card_insert_of_notMem (fun h1 ↦ by have := hAR h1; simp [R] at this), hcardA]
      omega⟩, by simp [hij.symm, show j ∉ A from fun h1 ↦ by have := hAR h1; simp [R] at this]⟩
  have hpos : 0 < singleMarginal P i - singleMarginal P j := by
    rw [hdiff]; refine Finset.sum_pos (fun S hS ↦ ?_) hne
    rcases (Finset.mem_filter.mp hS).2 with ⟨hiS, hjS⟩
    have hswap_pos : 0 < (P (permDrawSpace (Equiv.swap i j) S)).toReal :=
      weightedDrawLaw_pos _ _ k (by omega) _
    have hexp_gt : 1 < Real.exp γ := Real.one_lt_exp_iff.mpr hγ
    have hle : Real.exp γ * (P (permDrawSpace (Equiv.swap i j) S)).toReal ≤ (P S).toReal :=
      exp_mul_hotMarginalLaw_swap_le (m := m) (k := k) (h := h) (by omega) hγ.le hi hj hiS hjS
    nlinarith
  linarith

/-- For $0 < k < m$, $0 < h < m$, and $\gamma > 0$, `hotMarginalLaw` has non-uniform marginals. -/
theorem not_hasUniformSingleMarginals_hotMarginalLaw {m k h : ℕ} (hk : 0 < k) (hkm : k < m)
    (hh : 0 < h) (hhm : h < m) {γ : ℝ} (hγ : 0 < γ) :
    ¬ HasUniformSingleMarginals (hotMarginalLaw m k h (by omega) γ) := by
  intro hunif; let i : Fin m := ⟨0, by omega⟩; let j : Fin m := ⟨h, by omega⟩
  have hlt := singleMarginal_hotMarginalLaw_lt (h := h) hk hkm hγ (i := i) (j := j) hh le_rfl
  have hu := (hasUniformSingleMarginals_iff _).mp hunif
  rw [hu i, hu j] at hlt; exact lt_irrefl _ hlt

/-- For $0 < k < m$, $0 < h < m$, and $\gamma > 0$, `hotMarginalLaw` is strictly non-uniform. -/
theorem hotMarginalLaw_ne_uniformDrawLaw {m k h : ℕ} (hk : 0 < k) (hkm : k < m)
    (hh : 0 < h) (hhm : h < m) {γ : ℝ} (hγ : 0 < γ) :
    hotMarginalLaw m k h (by omega) γ ≠ uniformDrawLaw m k (by omega) := fun heq ↦
  not_hasUniformSingleMarginals_hotMarginalLaw hk hkm hh hhm hγ
    (heq ▸ hasUniformSingleMarginals_uniformDrawLaw (by omega))

/-! ### 3. Serial-stickiness alternative: stationary Markov chain on $\Omega_{m,k}$ -/

private lemma choose_pred_mul_eq {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    m * Nat.choose (m - 1) (k - 1) = k * Nat.choose m k := by
  have h := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_add_cancel (by omega : 1 ≤ k)] at h; linarith

private lemma sum_drawOverlap_eq {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (S : DrawSpace m k) :
    ∑ T : DrawSpace m k, drawOverlap S T = (k : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ) := by
  have hinner : ∀ i : Fin m,
      ∑ T : DrawSpace m k, incidenceVec T i = (Nat.choose (m - 1) (k - 1) : ℝ) := fun i ↦ by
    have hsm := singleMarginal_uniformDrawLaw hkm i
    rw [singleMarginal_def, integral_pmf_toMeasure] at hsm
    simp_rw [uniformDrawLaw_apply_toReal] at hsm; rw [← Finset.mul_sum] at hsm
    have hcmk : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hsum : ∑ T : DrawSpace m k, incidenceVec T i =
        (Nat.choose m k : ℝ) * ((k : ℝ) / (m : ℝ)) := by
      simpa [← mul_assoc, mul_inv_cancel₀ hcmk] using congrArg ((Nat.choose m k : ℝ) * ·) hsm
    rw [hsum]; field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
    linarith [(by exact_mod_cast choose_pred_mul_eq hk hkm :
      (m : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose m k : ℝ))]
  simp_rw [drawOverlap_comm S, drawOverlap_eq_sum_mem_incidenceVec]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, S.2, nsmul_eq_mul]

/-- Pure serial-stickiness kernel assigning mass $|S \cap T| / (k \binom{m - 1}{k - 1})$. -/
noncomputable def pureStickyKernel {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (S : DrawSpace m k) :
    PMF (DrawSpace m k) :=
  pmfOfReal (fun T ↦ drawOverlap S T / ((k : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ)))
    (fun T ↦ div_nonneg (by rw [drawOverlap_def]; exact Nat.cast_nonneg _) (by positivity)) <| by
      rw [← Finset.sum_div, sum_drawOverlap_eq hk hkm S]
      exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne')
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))

@[simp, grind =]
theorem pureStickyKernel_apply {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (S T : DrawSpace m k) :
    pureStickyKernel hk hkm S T =
      ENNReal.ofReal (drawOverlap S T / ((k : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ))) :=
  pmfOfReal_apply _ _ _ T

theorem pureStickyKernel_apply_toReal {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (S T : DrawSpace m k) :
    (pureStickyKernel hk hkm S T).toReal =
      drawOverlap S T / ((k : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ)) :=
  pmfOfReal_apply_toReal _ _ _ T

/-- Section 4 **serial-stickiness** transition kernel $(1 - \rho) U + \rho K_{\mathrm{sticky}}$. -/
noncomputable def stickyKernel {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (S : DrawSpace m k) : PMF (DrawSpace m k) :=
  pmfMix (uniformDrawLaw m k hkm) (pureStickyKernel hk hkm S) ρ hρ₀ hρ₁

theorem stickyKernel_def {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (S : DrawSpace m k) :
    stickyKernel hk hkm ρ hρ₀ hρ₁ S =
      pmfMix (uniformDrawLaw m k hkm) (pureStickyKernel hk hkm S) ρ hρ₀ hρ₁ := by rfl

/-- At $\rho = 0$, `stickyKernel` reduces to the independent uniform kernel. -/
theorem stickyKernel_zero {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (S : DrawSpace m k) :
    stickyKernel hk hkm 0 le_rfl zero_le_one S = uniformDrawLaw m k hkm := by
  ext T; rw [stickyKernel_def, pmfMix_apply]; simp

/-- Symmetry of the serial-stickiness kernel: $K_\rho(S, T) = K_\rho(T, S)$. -/
theorem stickyKernel_symm {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (S T : DrawSpace m k) :
    stickyKernel hk hkm ρ hρ₀ hρ₁ S T = stickyKernel hk hkm ρ hρ₀ hρ₁ T S := by
  simp only [stickyKernel_def, pmfMix_apply, uniformDrawLaw_apply_toReal,
    pureStickyKernel_apply_toReal, drawOverlap_comm S T]

/-- The uniform draw law $U$ is stationary for `stickyKernel`. -/
theorem stickyKernel_stationary {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) :
    (uniformDrawLaw m k hkm).bind (stickyKernel hk hkm ρ hρ₀ hρ₁) = uniformDrawLaw m k hkm := by
  ext T; rw [PMF.bind_apply, tsum_fintype, Finset.sum_congr rfl (fun S _ ↦ by
    rw [uniformDrawLaw_apply, ← uniformDrawLaw_apply hkm T, stickyKernel_symm]), ← Finset.mul_sum,
    show ∑ S : DrawSpace m k, stickyKernel hk hkm ρ hρ₀ hρ₁ T S = 1 from by
      simpa [tsum_fintype] using (stickyKernel hk hkm ρ hρ₀ hρ₁ T).tsum_coe, mul_one]

/-- Section 4 **serial-stickiness** Markov transcript law on `Transcript m k n` with $X_0 \sim U$
and $X_{t+1} \mid X_t \sim K_\rho(X_t, \cdot)$. -/
noncomputable def serialStickyTranscriptPMF {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : (n : ℕ) → PMF (Transcript m k n)
  | 0 => PMF.pure Fin.elim0
  | 1 => (uniformDrawLaw m k hkm).map (fun S _ ↦ S)
  | n + 2 => (serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 1)).bind fun ω ↦
      (stickyKernel hk hkm ρ hρ₀ hρ₁ (ω (Fin.last n))).map
        (fun S ↦ Fin.snoc (α := fun _ ↦ DrawSpace m k) ω S)

private lemma serialStickyTranscriptPMF_succ_succ {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 2) =
      (serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 1)).bind fun ω ↦
        (stickyKernel hk hkm ρ hρ₀ hρ₁ (ω (Fin.last n))).map
          (fun S ↦ Fin.snoc (α := fun _ ↦ DrawSpace m k) ω S) := rfl

private lemma map_serialSticky_prefix {m k : ℕ} {α : Type*} (hk : 0 < k) (hkm : k ≤ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) (f : Transcript m k (n + 2) → α)
    (g : Transcript m k (n + 1) → α)
    (hfg : ∀ ω S, f (Fin.snoc (α := fun _ ↦ DrawSpace m k) ω S) = g ω) :
    (serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 2)).map f =
      (serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 1)).map g := by
  rw [serialStickyTranscriptPMF_succ_succ, PMF.map_bind]
  simp_rw [PMF.map_comp, Function.comp_def, hfg,
    show ∀ ω : Transcript m k (n + 1),
      (stickyKernel hk hkm ρ hρ₀ hρ₁ (ω (Fin.last n))).map (fun _ ↦ g ω) = PMF.pure (g ω)
    from fun _ ↦ PMF.map_const _ _]
  exact PMF.bind_pure_comp g _

/-- Every single-draw marginal of `serialStickyTranscriptPMF` is exactly `uniformDrawLaw`. -/
theorem map_eval_serialStickyTranscriptPMF {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) (t : Fin n) :
    (serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ n).map (fun ω ↦ ω t) = uniformDrawLaw m k hkm := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    cases n with
    | zero =>
      simp only [serialStickyTranscriptPMF, PMF.map_comp, Function.comp_def]; exact PMF.map_id _
    | succ n =>
      refine Fin.lastCases ?_ (fun i ↦
        (map_serialSticky_prefix hk hkm ρ hρ₀ hρ₁ n _ (fun ω ↦ ω i)
          (fun _ _ ↦ Fin.snoc_castSucc ..)).trans (ih i)) t
      rw [serialStickyTranscriptPMF_succ_succ, PMF.map_bind]
      simp_rw [PMF.map_comp, Function.comp_def, Fin.snoc_last,
        show (fun S : DrawSpace m k ↦ S) = id from rfl, PMF.map_id]
      exact (PMF.bind_map _ (fun ω : Transcript m k (n + 1) ↦ ω (Fin.last n))
        (stickyKernel hk hkm ρ hρ₀ hρ₁)).symm.trans
        (by rw [ih (Fin.last n), stickyKernel_stationary])

private lemma map_consec_last_serialSticky {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    (serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 2)).map
        (fun ω ↦ (ω (Fin.last n).castSucc, ω (Fin.last n).succ)) =
      (uniformDrawLaw m k hkm).bind fun S ↦
        (stickyKernel hk hkm ρ hρ₀ hρ₁ S).map fun T ↦ (S, T) := by
  rw [serialStickyTranscriptPMF_succ_succ, PMF.map_bind]
  simp_rw [PMF.map_comp, Function.comp_def, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  exact (PMF.bind_map _ (fun ω : Transcript m k (n + 1) ↦ ω (Fin.last n))
    (fun S ↦ (stickyKernel hk hkm ρ hρ₀ hρ₁ S).map fun T ↦ (S, T))).symm.trans
    (by rw [map_eval_serialStickyTranscriptPMF])

/-- Every consecutive pair $(X_t, X_{t+1})$ of `serialStickyTranscriptPMF` has exact joint law
$U \otimes K_\rho$. -/
theorem map_consec_serialStickyTranscriptPMF {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) (t : Fin (n + 1)) :
    (serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 2)).map (fun ω ↦ (ω t.castSucc, ω t.succ)) =
      (uniformDrawLaw m k hkm).bind fun S ↦
        (stickyKernel hk hkm ρ hρ₀ hρ₁ S).map fun T ↦ (S, T) := by
  induction n with
  | zero =>
    obtain rfl : t = Fin.last 0 := Fin.ext (by omega)
    exact map_consec_last_serialSticky hk hkm ρ hρ₀ hρ₁ 0
  | succ n ih =>
    refine Fin.lastCases (map_consec_last_serialSticky hk hkm ρ hρ₀ hρ₁ (n + 1)) (fun i ↦ ?_) t
    exact (map_serialSticky_prefix hk hkm ρ hρ₀ hρ₁ (n + 1) _ (fun ω ↦ (ω i.castSucc, ω i.succ))
      (fun _ _ ↦ by rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc])).trans (ih i)

/-- Expected overlap with $S$ under `pureStickyKernel`: $1 + (k - 1)^2 / (m - 1)$. -/
theorem integral_drawOverlap_pureStickyKernel {m k : ℕ} (hm2 : 2 ≤ m) (hk : 0 < k) (hkm : k ≤ m)
    (S : DrawSpace m k) :
    ∫ T, drawOverlap S T ∂(pureStickyKernel hk hkm S).toMeasure =
      1 + ((k : ℝ) - 1) ^ 2 / ((m : ℝ) - 1) := by
  have hcmk : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  have hcm1 : (Nat.choose (m - 1) (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hvar := variance_drawOverlap_uniformDrawLaw hm2 hkm S
  rw [variance_eq_sub (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (∑ T : DrawSpace m k, ‖drawOverlap T S‖) (Filter.Eventually.of_forall fun T ↦
        Finset.single_le_sum (fun T' _ ↦ norm_nonneg (drawOverlap T' S)) (Finset.mem_univ T))),
    integral_drawOverlap_uniformDrawLaw (by omega) hkm S] at hvar
  have hsum_sq : ∑ T : DrawSpace m k, (drawOverlap S T) ^ 2 =
      (Nat.choose m k : ℝ) * (serialOverlapVar m k + (serialOverlapMean m k) ^ 2) := by
    have h2 : ∫ T, ((fun T ↦ drawOverlap T S) ^ 2) T ∂(uniformDrawLaw m k hkm).toMeasure =
        serialOverlapVar m k + (serialOverlapMean m k) ^ 2 := by linarith
    rw [integral_pmf_toMeasure] at h2
    have hsq : (Nat.choose m k : ℝ)⁻¹ * ∑ T : DrawSpace m k, (drawOverlap S T) ^ 2 =
        serialOverlapVar m k + (serialOverlapMean m k) ^ 2 := by
      simpa [Pi.pow_apply, uniformDrawLaw_apply_toReal, drawOverlap_comm _ S,
        ← Finset.mul_sum] using h2
    simpa [← mul_assoc, mul_inv_cancel₀ hcmk] using congrArg ((Nat.choose m k : ℝ) * ·) hsq
  have hmul : (Nat.choose m k : ℝ) * (k : ℝ) = (m : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ) := by
    linarith [(by exact_mod_cast choose_pred_mul_eq hk hkm :
      (m : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose m k : ℝ))]
  rw [integral_pmf_toMeasure]
  simp_rw [pureStickyKernel_apply_toReal, div_mul_eq_mul_div, ← sq, ← Finset.sum_div, hsum_sq,
    serialOverlapVar_def, serialOverlapMean_def]
  field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0),
    sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1) : (m : ℝ) ≠ 1),
    Nat.cast_ne_zero.mpr hk.ne', hcmk, hcm1]; rw [hmul]; ring

/-- Expected overlap with $S$ under `stickyKernel`: $k^2 / m + \rho (m - k)^2 / (m (m - 1))$. -/
theorem integral_drawOverlap_stickyKernel {m k : ℕ} (hm2 : 2 ≤ m) (hk : 0 < k) (hkm : k ≤ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (S : DrawSpace m k) :
    ∫ T, drawOverlap S T ∂(stickyKernel hk hkm ρ hρ₀ hρ₁ S).toMeasure =
      serialOverlapMean m k + ρ * (((m : ℝ) - (k : ℝ)) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) := by
  rw [stickyKernel_def, integral_pmfMix, integral_drawOverlap_pureStickyKernel hm2 hk hkm S,
    show ∫ T, drawOverlap S T ∂(uniformDrawLaw m k hkm).toMeasure = serialOverlapMean m k from by
      simpa [drawOverlap_comm] using integral_drawOverlap_uniformDrawLaw (by omega) hkm S,
    serialOverlapMean_def]
  field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0),
    sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1) : (m : ℝ) ≠ 1)]; ring

private lemma integral_pmf_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (P : PMF α) (f : α → ℝ) :
    ∫ a, f a ∂P.toMeasure = ∑ a : α, (P a).toReal * f a := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Measure.real, P.toMeasure_apply_singleton a (DiscreteMeasurableSpace.forall_measurableSet
      {a}), smul_eq_mul]

private lemma integral_pmf_bind_map_prod {α β : Type*} [Fintype α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] (P : PMF α) (K : α → PMF β) (g : α × β → ℝ) :
    ∫ p, g p ∂(P.bind fun a ↦ (K a).map fun b ↦ (a, b)).toMeasure =
      ∑ a : α, (P a).toReal * ∫ b, g (a, b) ∂(K a).toMeasure := by
  let _ := Fintype.ofFinite β; rw [integral_pmf_fintype]
  rw [Finset.sum_congr rfl (fun p _ ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ a) (PMF.apply_ne_top _ p)),
      Finset.sum_congr rfl (fun _ _ ↦ ENNReal.toReal_mul), Finset.sum_mul]), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, ← integral_pmf_fintype,
    ← PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Exact expected empirical consecutive overlap under `serialStickyTranscriptPMF` of length
$n + 2$: $\frac{k^2}{m} + \rho \frac{(m - k)^2}{m(m - 1)}$. -/
theorem integral_serialOverlapMeanTranscript_serialSticky {m k : ℕ} (hm2 : 2 ≤ m) (hk : 0 < k)
    (hkm : k ≤ m) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    ∫ ω, serialOverlapMeanTranscript ω
        ∂(serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 2)).toMeasure =
      serialOverlapMean m k + ρ * (((m : ℝ) - (k : ℝ)) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) := by
  simp_rw [serialOverlapMeanTranscript_def]
  rw [integral_const_mul, integral_pmf_fintype,
    Finset.sum_congr rfl (fun _ _ ↦ Finset.mul_sum _ _ _), Finset.sum_comm]
  have hterm : ∀ t : Fin (n + 1),
      ∑ ω : Transcript m k (n + 2),
          (serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 2) ω).toReal *
            drawOverlap (ω t.succ) (ω t.castSucc) =
        serialOverlapMean m k + ρ * (((m : ℝ) - (k : ℝ)) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) := by
    intro t; rw [← integral_pmf_fintype]
    have hmap := integral_map
      (μ := (serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ (n + 2)).toMeasure)
      (φ := fun ω : Transcript m k (n + 2) ↦ (ω t.castSucc, ω t.succ))
      (f := fun p : DrawSpace m k × DrawSpace m k ↦ drawOverlap p.2 p.1)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete,
      map_consec_serialStickyTranscriptPMF hk hkm ρ hρ₀ hρ₁ n t] at hmap
    rw [← hmap, integral_pmf_bind_map_prod]
    simp_rw [drawOverlap_comm _ _, integral_drawOverlap_stickyKernel hm2 hk hkm ρ hρ₀ hρ₁,
      ← Finset.sum_mul, sum_pmf_toReal, one_mul]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul]

/-- Whenever $2 \le m$, $0 < k < m$, and $\rho > 0$, the expected consecutive overlap under
`serialStickyTranscriptPMF` is strictly greater than `serialOverlapMean m k`. -/
theorem serialOverlapMean_lt_integral_serialSticky {m k : ℕ} (hm2 : 2 ≤ m) (hk : 0 < k)
    (hkm : k < m) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (n : ℕ) :
    serialOverlapMean m k <
      ∫ ω, serialOverlapMeanTranscript ω
        ∂(serialStickyTranscriptPMF (m := m) hk (by omega) ρ hρ₀.le hρ₁ (n + 2)).toMeasure := by
  rw [integral_serialOverlapMeanTranscript_serialSticky hm2 hk (hkm := hkm.le) ρ hρ₀.le hρ₁ n]
  linarith [mul_pos hρ₀ (div_pos (sq_pos_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hkm)))
    (mul_pos (Nat.cast_pos.mpr (by omega : 0 < m))
      (sub_pos.mpr (by exact_mod_cast (by omega : 1 < m) : (1 : ℝ) < (m : ℝ)))))]

end Papers.arxiv_2606_22034
