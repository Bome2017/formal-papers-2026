module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Podvigin, V. V. Ryzhikov, "The full
   diapason of convergence rates of Birkhoff averages for ergodic flows", arXiv:2601.21404,
   https://arxiv.org/abs/2601.21404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2601_21404.MaximumRate
public import Papers.arxiv_2601_21404.TorusWinding
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Arbitrarily Slow Birkhoff Convergence for Irrational Torus Windings

This module formalizes Section 5 (**Theorem 5.1**, ) of Podvigin and Ryzhikov
(`arXiv:2601.21404`), proving unconditionally under standard Lean axioms that for every irrational
slope $c \in \mathbb{R}$, along the linear torus winding
$T_t(x, y) = (x + t, y + c t) \pmod{1}$ on `UnitAddTorus (Fin 2)` with Haar probability measure
`volume`, and for every eventually-positive rate function $\varphi(t) \to 0$, there exists a
continuous zero-mean observable $f : \mathrm{UnitAddTorus}(\mathrm{Fin}\,2) \to \mathbb{R}$ such
that $\limsup_{t \to +\infty} |A(f, t, z)| / \varphi(t) = +\infty$ for `volume`-almost every $z$.

## Main declarations

- `Papers.arxiv_2601_21404.exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage`:
  **Theorem 5.1** constructing a continuous zero-mean observable with slow
  Birkhoff convergence along `torusWindingFlow c` for every eventually-positive rate
  $\varphi(t) \to 0$.
- `Papers.arxiv_2601_21404.exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage_nhdsGT`:
  specialization of Theorem 5.1 to rates $\varphi(t) \to +0$ (`Tendsto φ atTop (𝓝[>] 0)`).
- `Papers.arxiv_2601_21404.exists_continuous_zeroMean_torusWinding_slow_witness`: concrete
  zero-parameter non-vacuity witness instantiating Theorem 5.1 at slope $c = \sqrt{2}$ and rate
  $\varphi(t) = 1 / \log t$.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21404

section ContinuousBumpSeries

private lemma isOpen_image_torusParallelogramMap (c : ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    IsOpen (Function.uncurry (torusParallelogramMap c) '' U) := by
  let L : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p ↦ (p.2, p.1 + c * p.2), invFun := fun q ↦ (q.2 - c * q.1, q.1)
      left_inv := fun ⟨v, s⟩ ↦ Prod.ext (by dsimp only; ring) rfl
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (by dsimp only; ring)
      continuous_toFun := continuous_snd.prodMk
        (continuous_fst.add (continuous_const.mul continuous_snd))
      continuous_invFun := (continuous_snd.sub (continuous_const.mul continuous_fst)).prodMk
        continuous_fst }
  rw [show Function.uncurry (torusParallelogramMap c) =
      Homeomorph.finTwoArrow.symm ∘ Prod.map QuotientAddGroup.mk QuotientAddGroup.mk ∘ L by
    ext ⟨v, s⟩ i; fin_cases i <;> simp [L]]
  exact (Homeomorph.finTwoArrow.symm.isOpenMap.comp ((IsOpenMap.prodMap
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))).comp L.isOpenMap)) U hU

private noncomputable def trapProfile (L η x : ℝ) : ℝ :=
  max 0 (min 1 (min (x / (η * L)) ((L - x) / (η * L))))

private lemma continuous_trapProfile (L η : ℝ) : Continuous (trapProfile L η) :=
  continuous_const.max (continuous_const.min
    ((continuous_id.div_const _).min ((continuous_const.sub continuous_id).div_const _)))

private lemma trapProfile_nonneg (L η x : ℝ) : 0 ≤ trapProfile L η x := le_max_left 0 _

private lemma trapProfile_le_one (L η x : ℝ) : trapProfile L η x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma trapProfile_eq_zero_of_le_zero {L η x : ℝ} (hηL : 0 < η * L) (hx : x ≤ 0) :
    trapProfile L η x = 0 :=
  max_eq_left (le_trans (min_le_right 1 _)
    (le_trans (min_le_left _ _) (div_nonpos_of_nonpos_of_nonneg hx hηL.le)))

private lemma trapProfile_eq_zero_of_ge {L η x : ℝ} (hηL : 0 < η * L) (hx : L ≤ x) :
    trapProfile L η x = 0 :=
  max_eq_left (le_trans (min_le_right 1 _)
    (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hηL.le)))

private lemma trapProfile_eq_one {L η x : ℝ} (hηL : 0 < η * L) (hx1 : η * L ≤ x)
    (hx2 : x ≤ L - η * L) : trapProfile L η x = 1 := by
  rw [trapProfile, min_eq_left (le_min ((one_le_div hηL).mpr hx1)
    ((one_le_div hηL).mpr (by linarith))), max_eq_right zero_le_one]

private noncomputable def chiProfile (Q η s : ℝ) : ℝ :=
  trapProfile (Q / 4) (4 * η) s - trapProfile (Q / 4) (4 * η) (s - Q / 2)

private lemma continuous_chiProfile (Q η : ℝ) : Continuous (chiProfile Q η) :=
  (continuous_trapProfile (Q / 4) (4 * η)).sub
    ((continuous_trapProfile (Q / 4) (4 * η)).comp (continuous_id.sub continuous_const))

private lemma abs_chiProfile_le_one (Q η s : ℝ) : |chiProfile Q η s| ≤ 1 := by
  dsimp only [chiProfile]; rw [abs_le]
  exact ⟨by linarith [trapProfile_nonneg (Q / 4) (4 * η) s,
      trapProfile_le_one (Q / 4) (4 * η) (s - Q / 2)],
    by linarith [trapProfile_le_one (Q / 4) (4 * η) s,
      trapProfile_nonneg (Q / 4) (4 * η) (s - Q / 2)]⟩

private lemma chiProfile_eq_zero_of_le_zero {Q η s : ℝ} (hQ : 0 < Q) (hη : 0 < η) (hs : s ≤ 0) :
    chiProfile Q η s = 0 := by
  have hηQ : 0 < (4 * η) * (Q / 4) := by positivity
  rw [chiProfile, trapProfile_eq_zero_of_le_zero hηQ hs,
    trapProfile_eq_zero_of_le_zero hηQ (by linarith), sub_zero]

private lemma chiProfile_eq_zero_of_ge {Q η s : ℝ} (hQ : 0 < Q) (hη : 0 < η) (hs : Q ≤ s) :
    chiProfile Q η s = 0 := by
  have hηQ : 0 < (4 * η) * (Q / 4) := by positivity
  rw [chiProfile, trapProfile_eq_zero_of_ge hηQ (by linarith),
    trapProfile_eq_zero_of_ge hηQ (by linarith), sub_zero]

private lemma chiProfile_eq_one {Q η s : ℝ} (hQ : 0 < Q) (hη : 0 < η)
    (hs1 : η * Q ≤ s) (hs2 : s ≤ (1 / 4 - η) * Q) : chiProfile Q η s = 1 := by
  have hηQ : 0 < (4 * η) * (Q / 4) := by positivity
  rw [chiProfile, trapProfile_eq_one hηQ (by linarith) (by linarith),
    trapProfile_eq_zero_of_le_zero hηQ (by linarith), sub_zero]

private lemma integral_chiProfile_eq_zero {Q η : ℝ} (hQ : 0 < Q) (hη : 0 < η) :
    ∫ s in (0 : ℝ)..Q, chiProfile Q η s = 0 := by
  let g : ℝ → ℝ := trapProfile (Q / 4) (4 * η)
  have hg_cont : Continuous g := continuous_trapProfile (Q / 4) (4 * η)
  have hηQ : 0 < (4 * η) * (Q / 4) := by positivity
  have hz0 : ∀ {a b : ℝ}, a ≤ b → (∀ u ∈ Icc a b, g u = 0) → ∫ u in a..b, g u = 0 :=
    fun hab hz ↦ (intervalIntegral.integral_congr (by rwa [uIcc_of_le hab])).trans
      intervalIntegral.integral_zero
  have hfirst : ∫ s in (0 : ℝ)..Q, g s = ∫ s in (0 : ℝ)..(Q / 4), g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Q / 4)) (hg_cont.intervalIntegrable (Q / 4) Q),
      hz0 (by linarith) (fun u hu ↦ trapProfile_eq_zero_of_ge hηQ hu.1), add_zero]
  have hsecond : ∫ s in (0 : ℝ)..Q, g (s - Q / 2) = ∫ s in (0 : ℝ)..(Q / 4), g s := by
    rw [intervalIntegral.integral_comp_sub_right g (Q / 2),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (0 - Q / 2) 0) (hg_cont.intervalIntegrable 0 (Q - Q / 2)),
      hz0 (by linarith) (fun u hu ↦ trapProfile_eq_zero_of_le_zero hηQ hu.2), zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Q / 4)) (hg_cont.intervalIntegrable (Q / 4) (Q - Q / 2)),
      hz0 (by linarith) (fun u hu ↦ trapProfile_eq_zero_of_ge hηQ hu.1), add_zero]
  have hsub_int : IntervalIntegrable (fun s : ℝ ↦ g (s - Q / 2)) volume 0 Q :=
    (hg_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 Q
  change ∫ s in (0 : ℝ)..Q, (g s - g (s - Q / 2)) = 0
  rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 Q) hsub_int,
    hfirst, hsecond, sub_self]

private lemma continuous_parallelogramObservable {c W : ℝ} {q : ℕ}
    (hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c))
      (Ioo 0 W ×ˢ Ioo 0 (q : ℝ)))
    {gℝ : ℝ × ℝ → ℝ} (hgℝ_cont : Continuous gℝ)
    {g : UnitAddTorus (Fin 2) → ℝ}
    (hg_mem : ∀ {v s : ℝ}, v ∈ Ioo 0 W → s ∈ Ioo 0 (q : ℝ) →
      g (torusParallelogramMap c v s) = gℝ (v, s))
    (hg_notMem : ∀ {z : UnitAddTorus (Fin 2)},
      z ∉ Function.uncurry (torusParallelogramMap c) '' (Ioo 0 W ×ˢ Ioo 0 (q : ℝ)) → g z = 0)
    (hbdry : (∀ s, gℝ (0, s) = 0) ∧ (∀ s, gℝ (W, s) = 0) ∧
      (∀ v, gℝ (v, 0) = 0) ∧ (∀ v, gℝ (v, (q : ℝ)) = 0)) :
    Continuous g := by
  let Φ : ℝ × ℝ → UnitAddTorus (Fin 2) := Function.uncurry (torusParallelogramMap c)
  let U : Set (ℝ × ℝ) := Ioo 0 W ×ˢ Ioo 0 (q : ℝ)
  rw [continuous_iff_continuousAt]; intro z; by_cases hzU : z ∈ Φ '' U
  · obtain ⟨p₀, hp₀, rfl⟩ := hzU
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have himg_open : IsOpen (Φ '' (U ∩ gℝ ⁻¹' Metric.ball (gℝ p₀) ε)) :=
      isOpen_image_torusParallelogramMap c
        ((isOpen_Ioo.prod isOpen_Ioo).inter (hgℝ_cont.isOpen_preimage _ Metric.isOpen_ball))
    refine Filter.mem_of_superset (himg_open.mem_nhds ⟨p₀, ⟨hp₀, Metric.mem_ball_self hε⟩, rfl⟩) ?_
    rintro _ ⟨⟨v, s⟩, ⟨⟨hv, hs⟩, hball⟩, rfl⟩
    change dist (g (torusParallelogramMap c v s)) (g (torusParallelogramMap c p₀.1 p₀.2)) < ε
    rw [hg_mem hv hs, hg_mem hp₀.1 hp₀.2]; exact hball
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    let Cε : Set (ℝ × ℝ) := (Icc 0 W ×ˢ Icc 0 (q : ℝ)) ∩ {p | ε ≤ |gℝ p|}
    have hCε_comp : IsCompact Cε := IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc)
      ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_const hgℝ_cont.abs))
      Set.inter_subset_left
    have hCε_sub : Cε ⊆ U := by
      rintro ⟨v, s⟩ ⟨⟨⟨hv0, hvW⟩, ⟨hs0, hsq⟩⟩, hge⟩
      have hne : gℝ (v, s) ≠ 0 := fun h0 ↦ by
        rw [Set.mem_ofPred_eq, h0, abs_zero] at hge; linarith
      refine ⟨⟨lt_of_le_of_ne hv0 ?_, lt_of_le_of_ne hvW ?_⟩,
        ⟨lt_of_le_of_ne hs0 ?_, lt_of_le_of_ne hsq ?_⟩⟩
      · rintro rfl; exact hne (hbdry.1 s)
      · rintro rfl; exact hne (hbdry.2.1 s)
      · rintro rfl; exact hne (hbdry.2.2.1 v)
      · rintro rfl; exact hne (hbdry.2.2.2 v)
    have hWε_open : IsOpen (Φ '' Cε)ᶜ :=
      ((hCε_comp.image (continuous_torusParallelogramMap c)).isClosed).isOpen_compl
    refine Filter.mem_of_superset (hWε_open.mem_nhds
      (fun hk ↦ hzU (Set.image_mono hCε_sub hk))) fun w hw ↦ ?_
    rw [Set.mem_ofPred_eq, hg_notMem hzU, Real.dist_eq, sub_zero]
    by_cases hwU : w ∈ Φ '' U
    · obtain ⟨p, hp, rfl⟩ := hwU
      dsimp only [Φ, Function.uncurry_def] at hp ⊢
      rw [hg_mem hp.1 hp.2]; by_contra! hge
      exact hw ⟨p, ⟨⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩, hge⟩, rfl⟩
    · rw [hg_notMem hwU, abs_zero]; exact hε

private noncomputable def profileObservable (c W : ℝ) (q : ℕ) (η : ℝ) (χ : ℝ → ℝ) (a : ℝ)
    (z : UnitAddTorus (Fin 2)) : ℝ :=
  @dite ℝ (∃ p : ℝ × ℝ, p ∈ Ioo 0 W ×ˢ Ioo 0 (q : ℝ) ∧
      torusParallelogramMap c p.1 p.2 = z) (Classical.propDecidable _)
    (fun h ↦ a * trapProfile W η h.choose.1 * χ h.choose.2) (fun _ ↦ 0)

private lemma profileObservable_apply_mem {c W : ℝ} {q : ℕ} {η : ℝ} {χ : ℝ → ℝ} {a v s : ℝ}
    (hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c))
      (Ioo 0 W ×ˢ Ioo 0 (q : ℝ)))
    (hv : v ∈ Ioo 0 W) (hs : s ∈ Ioo 0 (q : ℝ)) :
    profileObservable c W q η χ a (torusParallelogramMap c v s) =
      a * trapProfile W η v * χ s := by
  classical
  dsimp only [profileObservable]; split_ifs with h
  · rw [hinj h.choose_spec.1 (Set.mk_mem_prod hv hs) h.choose_spec.2]
  · exact absurd ⟨(v, s), ⟨hv, hs⟩, rfl⟩ h

private lemma profileObservable_apply_notMem {c W : ℝ} {q : ℕ} {η : ℝ} {χ : ℝ → ℝ} {a : ℝ}
    {z : UnitAddTorus (Fin 2)}
    (hz : z ∉ Function.uncurry (torusParallelogramMap c) '' (Ioo 0 W ×ˢ Ioo 0 (q : ℝ))) :
    profileObservable c W q η χ a z = 0 := by
  classical
  dsimp only [profileObservable]; split_ifs with h
  · exact absurd ⟨h.choose, h.choose_spec⟩ hz
  · rfl

private lemma continuous_profileObservable {c W : ℝ} (hW_pos : 0 < W) {q : ℕ}
    {η a : ℝ} (hη : 0 < η) {χ : ℝ → ℝ} (hχ_cont : Continuous χ)
    (hχ_zero : χ 0 = 0 ∧ χ (q : ℝ) = 0)
    (hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c))
      (Ioo 0 W ×ˢ Ioo 0 (q : ℝ))) :
    Continuous (profileObservable c W q η χ a) :=
  have hηW : 0 < η * W := mul_pos hη hW_pos
  continuous_parallelogramObservable hinj
    (gℝ := fun p : ℝ × ℝ ↦ a * trapProfile W η p.1 * χ p.2)
    ((continuous_const.mul ((continuous_trapProfile W η).comp continuous_fst)).mul
      (hχ_cont.comp continuous_snd))
    (fun hv hs ↦ profileObservable_apply_mem hinj hv hs)
    (fun hz ↦ profileObservable_apply_notMem hz)
    ⟨fun _ ↦ by dsimp only; rw [trapProfile_eq_zero_of_le_zero hηW le_rfl, mul_zero, zero_mul],
     fun _ ↦ by dsimp only; rw [trapProfile_eq_zero_of_ge hηW le_rfl, mul_zero, zero_mul],
     fun _ ↦ by dsimp only; rw [hχ_zero.1, mul_zero],
     fun _ ↦ by dsimp only; rw [hχ_zero.2, mul_zero]⟩

private noncomputable def blockObservable (c W : ℝ) (q : ℕ) (η a : ℝ)
    (z : UnitAddTorus (Fin 2)) : ℝ :=
  profileObservable c W q η (chiProfile (q : ℝ) η) a z

private lemma abs_blockObservable_le {c W : ℝ} {q : ℕ} {η a : ℝ} (ha : 0 ≤ a)
    (z : UnitAddTorus (Fin 2)) : |blockObservable c W q η a z| ≤ a := by
  classical
  dsimp only [blockObservable, profileObservable]; split_ifs with hex
  · rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (trapProfile_nonneg W η hex.choose.1)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (trapProfile_le_one W η hex.choose.1) ha)
      (abs_chiProfile_le_one (q : ℝ) η hex.choose.2) (abs_nonneg _)
      (mul_nonneg ha zero_le_one)).trans_eq (by ring)
  · rw [abs_zero]; exact ha

private lemma continuous_blockObservable {c W : ℝ} (hW_pos : 0 < W) {q : ℕ} (hq : 0 < q)
    {η a : ℝ} (hη : 0 < η)
    (hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c))
      (Ioo 0 W ×ˢ Ioo 0 (q : ℝ))) :
    Continuous (blockObservable c W q η a) :=
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  continuous_profileObservable hW_pos hη (continuous_chiProfile _ _)
    ⟨chiProfile_eq_zero_of_le_zero hqR hη le_rfl, chiProfile_eq_zero_of_ge hqR hη le_rfl⟩ hinj

private lemma integral_blockObservable_eq_zero {c W : ℝ} (hW_pos : 0 < W) {q : ℕ} (hq : 0 < q)
    {η a : ℝ} (hη : 0 < η)
    (hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c))
      (Ioo 0 W ×ˢ Ioo 0 (q : ℝ))) :
    ∫ z : UnitAddTorus (Fin 2), blockObservable c W q η a z = 0 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [integral_torusParallelogramMap hW_pos hq hinj (continuous_blockObservable hW_pos hq hη hinj)
    (fun _ hz ↦ profileObservable_apply_notMem hz),
    intervalIntegral.integral_of_le hW_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
  have hslice : ∫ s in Ioo 0 (q : ℝ), blockObservable c W q η a (torusParallelogramMap c v s) =
      ∫ s in Ioo 0 (q : ℝ), (a * trapProfile W η v) * chiProfile (q : ℝ) η s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      dsimp only [blockObservable]; rw [profileObservable_apply_mem hinj hv hs]
  rw [intervalIntegral.integral_of_le hqR.le, integral_Ioc_eq_integral_Ioo, hslice,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hqR.le, integral_chiProfile_eq_zero hqR hη, mul_zero]

private lemma intervalIntegral_abs_le_const {g : ℝ → ℝ} {C : ℝ}
    (hbdd : ∀ s : ℝ, |g s| ≤ C) {a b : ℝ} (hab : a ≤ b) :
    |∫ s in a..b, g s| ≤ C * (b - a) := by
  rw [intervalIntegral.integral_of_le hab]
  calc |∫ s in Ioc a b, g s|
      ≤ C * Measure.real volume (Ioc a b) := by
        simpa only [Real.norm_eq_abs] using
          norm_setIntegral_le_of_norm_le_const (f := g) (C := C) (s := Ioc a b) (μ := volume)
            measure_Ioc_lt_top (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hbdd s)
    _ = C * (b - a) := by rw [Real.volume_real_Ioc_of_le hab]

private lemma abs_integral_blockObservable_le {c : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Int.gcd p q = 1) {β W : ℝ} (hβ_lt : β < 1)
    (happrox : |c - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 = β)
    (hW : W = (1 - β) / (q : ℝ)) (hW_pos : 0 < W)
    {η a : ℝ} (hη : 0 < η) (ha : 0 ≤ a)
    (z : UnitAddTorus (Fin 2)) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) :
    |∫ s in t₁..t₂, blockObservable c W q η a (torusWindingFlow c s z)| ≤
      2 * a * (q : ℝ) := by
  let Q : ℝ := (q : ℝ); have hQ_pos : 0 < Q := Nat.cast_pos.mpr hq
  have hinj_ico := torusParallelogramMap_injOn hq hcop hβ_lt happrox hW
  have hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c)) (Ioo 0 W ×ˢ Ioo 0 Q) :=
    hinj_ico.mono (Set.prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self)
  let R : Set (UnitAddTorus (Fin 2)) :=
    Function.uncurry (torusParallelogramMap c) '' (Ioo 0 W ×ˢ Ioo 0 Q)
  let g : ℝ → ℝ := fun s ↦ blockObservable c W q η a (torusWindingFlow c s z)
  have hg_cont : Continuous g := (continuous_blockObservable hW_pos hq hη hinj).comp
    (continuous_pi fun i ↦ by
      simp only [torusWindingFlow_apply]
      exact ((AddCircle.continuous_mk' 1).comp
        (continuous_id.mul continuous_const)).add continuous_const)
  have hg_bdd : ∀ s : ℝ, |g s| ≤ a := fun s ↦ abs_blockObservable_le ha _
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    hg_cont.intervalIntegrable u v
  have hno_entry : ∀ b₁ : ℝ,
      (∀ s₀ ∈ Ioo b₁ (b₁ + Q), torusWindingFlow c s₀ z ∉ R) →
      ∫ s in b₁..(b₁ + Q), g s = 0 := fun b₁ hexR ↦ by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
      profileObservable_apply_notMem (hexR s hs)
  have hentry_sep : ∀ {s₁ s₂ v₁ v₂ : ℝ}, v₁ ∈ Ioo 0 W → v₂ ∈ Ioo 0 W →
      torusWindingFlow c s₁ z = torusParallelogramMap c v₁ 0 →
      torusWindingFlow c s₂ z = torusParallelogramMap c v₂ 0 → s₁ < s₂ → s₁ + Q ≤ s₂ := by
    intro s₁ s₂ v₁ v₂ hv₁ hv₂ hs₁ hs₂ hlt; by_contra! hclose
    have hflow : Function.uncurry (torusParallelogramMap c) (v₂, 0) =
        Function.uncurry (torusParallelogramMap c) (v₁, s₂ - s₁) := by
      dsimp only [Function.uncurry_apply_pair]
      conv_lhs => rw [← hs₂, show s₂ = s₁ + (s₂ - s₁) by ring, torusWindingFlow_add, hs₁,
        torusParallelogramMap_vadd, zero_add]
    have hp_eq := hinj_ico ⟨⟨hv₂.1.le, hv₂.2⟩, ⟨le_rfl, hQ_pos⟩⟩
      ⟨⟨hv₁.1.le, hv₁.2⟩, ⟨sub_nonneg.mpr hlt.le, by linarith⟩⟩ hflow
    linarith [congrArg Prod.snd hp_eq]
  have hentry_zero : ∀ {t₀ v₀ : ℝ}, v₀ ∈ Ioo 0 W →
      torusWindingFlow c t₀ z = torusParallelogramMap c v₀ 0 →
      ∫ s in t₀..(t₀ + Q), g s = 0 := fun {t₀ v₀} hv₀ ht₀ ↦ by
    have hslice : ∫ u in Ioo 0 Q, g (t₀ + u) =
        ∫ u in Ioo 0 Q, (a * trapProfile W η v₀) * chiProfile (q : ℝ) η u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp only [g, blockObservable]
        rw [torusWindingFlow_add, ht₀, torusParallelogramMap_vadd, zero_add,
          profileObservable_apply_mem hinj hv₀ hu]
    rw [(by simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left g t₀ (a := 0) (b := Q)).symm :
        ∫ s in t₀..(t₀ + Q), g s = ∫ u in (0 : ℝ)..Q, g (t₀ + u)),
      intervalIntegral.integral_of_le hQ_pos.le, integral_Ioc_eq_integral_Ioo, hslice,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hQ_pos.le, integral_chiProfile_eq_zero hQ_pos hη, mul_zero]
  have hshift_entry : ∀ {s u v : ℝ}, torusParallelogramMap c v u = torusWindingFlow c s z →
      torusWindingFlow c (s - u) z = torusParallelogramMap c v 0 := fun {s u v} hs_eq ↦ by
    have hflow := torusWindingFlow_add c (s - u) u z; rw [sub_add_cancel, ← hs_eq] at hflow
    have hneg := congrArg (torusWindingFlow c (-u)) hflow
    rw [← torusWindingFlow_add, add_neg_cancel, torusWindingFlow_zero,
      torusParallelogramMap_vadd, add_neg_cancel] at hneg
    exact hneg.symm
  let IsAligned : ℝ → Prop := fun b₀ ↦ ∀ s ≥ b₀, torusWindingFlow c s z ∈ R →
    ∃ t ≥ b₀, ∃ v ∈ Ioo 0 W,
      torusWindingFlow c t z = torusParallelogramMap c v 0 ∧ s ∈ Ioo t (t + Q)
  have halign_of_entry : ∀ {t₀ v₀ : ℝ}, v₀ ∈ Ioo 0 W →
      torusWindingFlow c t₀ z = torusParallelogramMap c v₀ 0 → IsAligned (t₀ + Q) := by
    intro t₀ v₀ hv₀ ht₀ s _ ⟨⟨v', u'⟩, ⟨hv', hu'⟩, hs_eq⟩
    dsimp only [Function.uncurry_apply_pair] at hs_eq; have ht'_eq := hshift_entry hs_eq
    exact ⟨s - u', hentry_sep hv₀ hv' ht₀ ht'_eq (by linarith [hu'.2]),
      v', hv', ht'_eq, ⟨by linarith [hu'.1], by linarith [hu'.2]⟩⟩
  have hbound_ind : ∀ N : ℕ,
      (∀ b₁ b₂ : ℝ, IsAligned b₁ → b₁ ≤ b₂ → b₂ - b₁ ≤ (N : ℝ) * Q →
        |∫ s in b₁..b₂, g s| ≤ a * Q) ∧
      (∀ b₁ b₂ : ℝ, b₁ ≤ b₂ → b₂ - b₁ ≤ (N : ℝ) * Q → |∫ s in b₁..b₂, g s| ≤ 2 * a * Q) := by
    intro N; induction N using Nat.strongRecOn with
    | ind N ih =>
        have hsub_step : ∀ {b₁ b₂ t' : ℝ}, 1 ≤ N → b₂ - b₁ ≤ (N : ℝ) * Q → b₁ ≤ t' →
            b₂ - (t' + Q) ≤ ((N - 1 : ℕ) : ℝ) * Q := fun {b₁ b₂ t'} hN1 hbN hbt ↦ by
          rw [Nat.cast_sub hN1, Nat.cast_one]; nlinarith
        have hpartA : ∀ b₁ b₂ : ℝ, IsAligned b₁ → b₁ ≤ b₂ → b₂ - b₁ ≤ (N : ℝ) * Q →
            |∫ s in b₁..b₂, g s| ≤ a * Q := fun b₁ b₂ halign hb₁₂ hbN ↦ by
          by_cases hshort : b₂ - b₁ ≤ Q
          · exact (intervalIntegral_abs_le_const hg_bdd hb₁₂).trans
              (mul_le_mul_of_nonneg_left hshort ha)
          · push Not at hshort
            have hN_ge2 : 2 ≤ N := by
              by_contra! hN1; have : (N : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hN1
              nlinarith
            have hN1_lt : N - 1 < N := Nat.sub_lt (by omega) zero_lt_one
            by_cases hexR : ∃ s₀ ∈ Ioo b₁ (b₁ + Q), torusWindingFlow c s₀ z ∈ R
            · obtain ⟨s₀, hs₀, hs₀R⟩ := hexR
              obtain ⟨t₀, ht₀_ge, v₀, hv₀, ht₀_eq, hs₀_mem⟩ := halign s₀ hs₀.1.le hs₀R
              have hpiece1 : ∫ s in b₁..t₀, g s = 0 := by
                rw [intervalIntegral.integral_of_le ht₀_ge, integral_Ioc_eq_integral_Ioo]
                refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
                  profileObservable_apply_notMem fun hsR ↦ ?_
                obtain ⟨t', ht'_ge, v', hv', ht'_eq, hs_mem⟩ := halign s hs.1.le hsR
                linarith [ht'_ge, hentry_sep hv' hv₀ ht'_eq ht₀_eq (hs_mem.1.trans hs.2),
                  hs₀_mem.1, hs₀.2]
              by_cases ht₀Q_le : t₀ + Q ≤ b₂
              · rw [← intervalIntegral.integral_add_adjacent_intervals
                    (hg_int b₁ (t₀ + Q)) (hg_int (t₀ + Q) b₂),
                  ← intervalIntegral.integral_add_adjacent_intervals
                    (hg_int b₁ t₀) (hg_int t₀ (t₀ + Q)),
                  hpiece1, hentry_zero hv₀ ht₀_eq, zero_add, zero_add]
                exact (ih (N - 1) hN1_lt).1 (t₀ + Q) b₂ (halign_of_entry hv₀ ht₀_eq)
                  ht₀Q_le (hsub_step (by omega) hbN ht₀_ge)
              · rw [← intervalIntegral.integral_add_adjacent_intervals
                    (hg_int b₁ t₀) (hg_int t₀ b₂), hpiece1, zero_add]
                exact (intervalIntegral_abs_le_const hg_bdd
                  (by linarith [hs₀_mem.1, hs₀.2])).trans
                    (mul_le_mul_of_nonneg_left (by linarith) ha)
            · push Not at hexR
              have halign_next : IsAligned (b₁ + Q) := fun s hs hsR ↦ by
                obtain ⟨t', ht'_ge, v', hv', ht'_eq, hs_mem⟩ := halign s (by linarith) hsR
                refine ⟨t', ?_, v', hv', ht'_eq, hs_mem⟩
                by_contra! ht'_lt; by_cases ht'_eq_b₁ : t' = b₁
                · subst ht'_eq_b₁; linarith [hs_mem.2]
                · have ht'_gt : b₁ < t' := lt_of_le_of_ne ht'_ge (Ne.symm ht'_eq_b₁)
                  let smid : ℝ := (t' + min (t' + Q) (b₁ + Q)) / 2
                  have hmin_gt : t' < min (t' + Q) (b₁ + Q) := lt_min (by linarith) (by linarith)
                  refine hexR smid ⟨by dsimp only [smid]; linarith,
                      by dsimp only [smid]; linarith [min_le_right (t' + Q) (b₁ + Q)]⟩
                    ⟨(v', smid - t'), ⟨hv', by dsimp only [smid]; linarith,
                      by dsimp only [smid]; linarith [min_le_left (t' + Q) (b₁ + Q)]⟩, ?_⟩
                  simp only [Function.uncurry_apply_pair]
                  conv_rhs => rw [show smid = t' + (smid - t') by ring, torusWindingFlow_add,
                    ht'_eq, torusParallelogramMap_vadd, zero_add]
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (hg_int b₁ (b₁ + Q)) (hg_int (b₁ + Q) b₂), hno_entry b₁ hexR, zero_add]
              exact (ih (N - 1) hN1_lt).1 (b₁ + Q) b₂ halign_next
                (by linarith) (hsub_step (by omega) hbN le_rfl)
        refine ⟨hpartA, fun b₁ b₂ hb₁₂ hbN ↦ ?_⟩
        by_cases hshort : b₂ - b₁ ≤ 2 * Q
        · exact (intervalIntegral_abs_le_const hg_bdd hb₁₂).trans
            (by nlinarith [mul_le_mul_of_nonneg_left hshort ha])
        · push Not at hshort
          have hN_ge3 : 3 ≤ N := by
            by_contra! hN2; have : (N : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hN2
            nlinarith
          have hN1_lt : N - 1 < N := Nat.sub_lt (by omega) zero_lt_one
          by_cases hexR : ∃ s₀ ∈ Ioo b₁ (b₁ + Q), torusWindingFlow c s₀ z ∈ R
          · obtain ⟨s₀, hs₀, ⟨⟨v₀, u₀⟩, ⟨hv₀, hu₀⟩, hs₀_eq⟩⟩ := hexR
            dsimp only [Function.uncurry_apply_pair] at hs₀_eq
            let t₀ : ℝ := s₀ - u₀; have ht₀_eq := hshift_entry hs₀_eq
            have ht₀_lo : b₁ - Q < t₀ := by dsimp only [t₀]; linarith [hs₀.1, hu₀.2]
            have ht₀_hi : t₀ < b₁ + Q := by dsimp only [t₀]; linarith [hs₀.2, hu₀.1]
            by_cases hb₁_le_t₀ : b₁ ≤ t₀
            · have h1 : |∫ s in b₁..t₀, g s| ≤ a * Q :=
                (intervalIntegral_abs_le_const hg_bdd hb₁_le_t₀).trans
                  (mul_le_mul_of_nonneg_left (by linarith) ha)
              have h3 := (ih (N - 1) hN1_lt).1 (t₀ + Q) b₂ (halign_of_entry hv₀ ht₀_eq)
                (by linarith) (hsub_step (by omega) hbN hb₁_le_t₀)
              rw [← intervalIntegral.integral_add_adjacent_intervals
                  (hg_int b₁ (t₀ + Q)) (hg_int (t₀ + Q) b₂),
                ← intervalIntegral.integral_add_adjacent_intervals
                  (hg_int b₁ t₀) (hg_int t₀ (t₀ + Q)), hentry_zero hv₀ ht₀_eq, add_zero]
              exact (abs_add_le _ _).trans (by linarith)
            · push Not at hb₁_le_t₀
              have h1 : |∫ s in b₁..(t₀ + Q), g s| ≤ a * Q :=
                (intervalIntegral_abs_le_const hg_bdd (by linarith : b₁ ≤ t₀ + Q)).trans
                  (mul_le_mul_of_nonneg_left (by linarith) ha)
              have h2 := hpartA (t₀ + Q) b₂ (halign_of_entry hv₀ ht₀_eq)
                (by linarith) (by linarith)
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (hg_int b₁ (t₀ + Q)) (hg_int (t₀ + Q) b₂)]
              exact (abs_add_le _ _).trans (by linarith)
          · push Not at hexR
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hg_int b₁ (b₁ + Q)) (hg_int (b₁ + Q) b₂), hno_entry b₁ hexR, zero_add]
            exact (ih (N - 1) hN1_lt).2 (b₁ + Q) b₂
              (by linarith) (hsub_step (by omega) hbN le_rfl)
  obtain ⟨N, hN⟩ := exists_nat_ge ((t₂ - t₁) / Q)
  exact (hbound_ind N).2 t₁ t₂ ht₁₂ ((div_le_iff₀ hQ_pos).mp hN)

private noncomputable def coreParallelogramSet (c W : ℝ) (q : ℕ) : Set (UnitAddTorus (Fin 2)) :=
  Function.uncurry (torusParallelogramMap c) ''
    (Ioo ((1 / 256 : ℝ) * W) ((1 - 1 / 256) * W) ×ˢ
      Ioo ((1 / 256 : ℝ) * (q : ℝ)) ((1 / 4 - 5 * (1 / 256)) * (q : ℝ)))

private lemma measurableSet_coreParallelogramSet (c W : ℝ) (q : ℕ) :
    MeasurableSet (coreParallelogramSet c W q) :=
  (isOpen_image_torusParallelogramMap c (isOpen_Ioo.prod isOpen_Ioo)).measurableSet

private lemma blockObservable_birkhoffAverage_eq_of_mem_core {c W : ℝ} (hW_pos : 0 < W)
    {q : ℕ} (hq : 0 < q) {a : ℝ}
    (hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c)) (Ioo 0 W ×ˢ Ioo 0 (q : ℝ)))
    {z : UnitAddTorus (Fin 2)} (hz : z ∈ coreParallelogramSet c W q) :
    MeasureTheory.flowBirkhoffAverage (torusWindingFlow c)
      (blockObservable c W q (1 / 256) a) ((1 / 64 : ℝ) * (q : ℝ)) z = a := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨⟨v, s⟩, ⟨hv, hs⟩, rfl⟩ := hz
  have hv_mem : v ∈ Ioo 0 W := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have ht_pos : 0 < (1 / 64 : ℝ) * (q : ℝ) := by positivity
  rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
    intervalIntegral.integral_congr (g := fun _ ↦ a) fun u hu ↦ ?_,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ ht_pos.ne']
  rw [uIcc_of_le ht_pos.le] at hu; dsimp only [Function.uncurry_apply_pair, blockObservable]
  rw [torusParallelogramMap_vadd, profileObservable_apply_mem hinj hv_mem
      ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩,
    trapProfile_eq_one (by positivity) (by linarith [hv.1]) (by linarith [hv.2]),
    chiProfile_eq_one hqR (by norm_num) (by linarith [hs.1, hu.1]) (by linarith [hs.2, hu.2])]
  ring

private lemma volume_coreParallelogramSet_ge {c W : ℝ} {q : ℕ} (hq : 0 < q) {β : ℝ}
    (hβ_le : β ≤ 2 / 3) (hW : W = (1 - β) / (q : ℝ))
    (hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c)) (Ioo 0 W ×ˢ Ioo 0 (q : ℝ))) :
    ENNReal.ofReal (1 / 144) ≤ volume (coreParallelogramSet c W q) := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hW_pos : 0 < W := by rw [hW]; exact div_pos (by linarith) hqR
  have hηv : 0 < (1 / 4 : ℝ) * ((1 - 2 * (1 / 256)) * W) := by positivity
  have hηs : 0 < (1 / 4 : ℝ) * ((1 / 4 - 6 * (1 / 256)) * (q : ℝ)) := by positivity
  let η : ℝ := 1 / 256
  let Φ : ℝ × ℝ → UnitAddTorus (Fin 2) := Function.uncurry (torusParallelogramMap c)
  let U : Set (ℝ × ℝ) := Ioo 0 W ×ˢ Ioo 0 (q : ℝ)
  let χv : ℝ → ℝ := fun v ↦ trapProfile ((1 - 2 * η) * W) (1 / 4) (v - η * W)
  let χs : ℝ → ℝ := fun s ↦ trapProfile ((1 / 4 - 6 * η) * (q : ℝ)) (1 / 4) (s - η * (q : ℝ))
  let gℝ : ℝ × ℝ → ℝ := fun p ↦ χv p.1 * χs p.2
  let g : UnitAddTorus (Fin 2) → ℝ := fun z ↦
    if h : ∃ p : ℝ × ℝ, p ∈ U ∧ Φ p = z then gℝ h.choose else 0
  have hg_mem : ∀ {v s : ℝ}, v ∈ Ioo 0 W → s ∈ Ioo 0 (q : ℝ) →
      g (torusParallelogramMap c v s) = gℝ (v, s) := fun {v s} hv hs ↦ by
    dsimp only [g]; split_ifs with h
    · rw [hinj h.choose_spec.1 (Set.mk_mem_prod hv hs) h.choose_spec.2]
    · exact absurd ⟨(v, s), ⟨hv, hs⟩, rfl⟩ h
  have hg_notMem : ∀ {z : UnitAddTorus (Fin 2)}, z ∉ Φ '' U → g z = 0 := fun hz ↦ by
    dsimp only [g]; split_ifs with h; exacts [absurd ⟨h.choose, h.choose_spec⟩ hz, rfl]
  have hgℝ_cont : Continuous gℝ :=
    (((continuous_trapProfile _ _).comp (continuous_id.sub continuous_const)).comp
      continuous_fst).mul
      (((continuous_trapProfile _ _).comp (continuous_id.sub continuous_const)).comp continuous_snd)
  have hg_cont : Continuous g :=
    continuous_parallelogramObservable hinj hgℝ_cont (fun hv hs ↦ hg_mem hv hs)
      (fun hz ↦ hg_notMem hz)
      ⟨fun _ ↦ by
          dsimp only [gℝ, χv, η]
          rw [trapProfile_eq_zero_of_le_zero hηv (by linarith), zero_mul],
       fun _ ↦ by
          dsimp only [gℝ, χv, η]
          rw [trapProfile_eq_zero_of_ge hηv (by linarith), zero_mul],
       fun _ ↦ by
          dsimp only [gℝ, χs, η]
          rw [trapProfile_eq_zero_of_le_zero hηs (by linarith), mul_zero],
       fun _ ↦ by
          dsimp only [gℝ, χs, η]
          rw [trapProfile_eq_zero_of_ge hηs (by linarith), mul_zero]⟩
  have hg_nonneg : ∀ z : UnitAddTorus (Fin 2), 0 ≤ g z := fun z ↦ by
    dsimp only [g]; split_ifs
    exacts [mul_nonneg (trapProfile_nonneg _ _ _) (trapProfile_nonneg _ _ _), le_rfl]
  have hg_le_ind : ∀ z : UnitAddTorus (Fin 2),
      g z ≤ (coreParallelogramSet c W q).indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
    by_cases hz : z ∈ coreParallelogramSet c W q
    · rw [indicator_of_mem hz]; dsimp only [g]; split_ifs
      · exact (mul_le_mul (trapProfile_le_one _ _ _) (trapProfile_le_one _ _ _)
          (trapProfile_nonneg _ _ _) zero_le_one).trans_eq (mul_one 1)
      · exact zero_le_one
    · rw [indicator_of_notMem hz]; by_cases hzR : z ∈ Φ '' U
      · obtain ⟨⟨v, s⟩, ⟨hv, hs⟩, rfl⟩ := hzR
        dsimp only [Φ, Function.uncurry_def] at hv hs ⊢; rw [hg_mem hv hs]; dsimp only [gℝ]
        have hnotC : (v, s) ∉ Ioo (η * W) ((1 - η) * W) ×ˢ
            Ioo (η * (q : ℝ)) ((1 / 4 - 5 * η) * (q : ℝ)) := fun hm ↦ hz ⟨(v, s), hm, rfl⟩
        by_cases hvC : v ∈ Ioo (η * W) ((1 - η) * W)
        · have hsC : s ∉ Ioo (η * (q : ℝ)) ((1 / 4 - 5 * η) * (q : ℝ)) := fun hm ↦ hnotC ⟨hvC, hm⟩
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hsC; dsimp only [χs, η] at hsC ⊢
          rcases hsC with hlo | hhi
          · rw [trapProfile_eq_zero_of_le_zero hηs (by linarith), mul_zero]
          · rw [trapProfile_eq_zero_of_ge hηs (by linarith), mul_zero]
        · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hvC; dsimp only [χv, η] at hvC ⊢
          rcases hvC with hlo | hhi
          · rw [trapProfile_eq_zero_of_le_zero hηv (by linarith), zero_mul]
          · rw [trapProfile_eq_zero_of_ge hηv (by linarith), zero_mul]
      · exact (hg_notMem hzR).le
  have hint_le : ∫ z : UnitAddTorus (Fin 2), g z ≤ volume.real (coreParallelogramSet c W q) := by
    have h1 := integral_mono
      (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top volume _)).integrable_indicator
        (measurableSet_coreParallelogramSet c W q)) hg_le_ind
    rwa [integral_indicator (measurableSet_coreParallelogramSet c W q), integral_const,
      Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one] at h1
  have hint_ge : (1 / 144 : ℝ) ≤ ∫ z : UnitAddTorus (Fin 2), g z := by
    rw [integral_torusParallelogramMap hW_pos hq hinj hg_cont (fun _ hz ↦ hg_notMem hz),
      intervalIntegral.integral_of_le hW_pos.le, integral_Ioc_eq_integral_Ioo]
    let Av : Set ℝ := Ioo ((1 / 3) * W) ((2 / 3) * W)
    let As : Set ℝ := Ioo ((1 / 16) * (q : ℝ)) ((1 / 8) * (q : ℝ))
    have hAv_sub : Av ⊆ Ioo 0 W := fun v ⟨hv1, hv2⟩ ↦ ⟨by linarith, by linarith⟩
    have hAs_sub : As ⊆ Ioo 0 (q : ℝ) := fun s ⟨hs1, hs2⟩ ↦ ⟨by linarith, by linarith⟩
    have hAv_ge : ∀ v ∈ Av, (1 / 16 : ℝ) * (q : ℝ) ≤
        ∫ s in (0 : ℝ)..(q : ℝ), g (torusParallelogramMap c v s) := fun v ⟨hv1, hv2⟩ ↦ by
      rw [intervalIntegral.integral_of_le hqR.le, integral_Ioc_eq_integral_Ioo]
      have hint_s : IntegrableOn (fun s : ℝ ↦ g (torusParallelogramMap c v s))
          (Ioo 0 (q : ℝ)) volume :=
        ((hg_cont.comp ((continuous_torusParallelogramMap c).comp
          (continuous_const.prodMk continuous_id))).integrableOn_Ioc).mono_set Ioo_subset_Ioc_self
      have hsub_s := setIntegral_mono_set hint_s (Filter.Eventually.of_forall fun _ ↦ hg_nonneg _)
        hAs_sub.eventuallySubset
      have hAs_eq : ∫ s in As, g (torusParallelogramMap c v s) = (1 / 16 : ℝ) * (q : ℝ) := by
        rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) measurableSet_Ioo fun s ⟨hs1, hs2⟩ ↦ by
            rw [hg_mem ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
            dsimp only [gℝ, χv, χs, η]
            rw [trapProfile_eq_one hηv (by linarith [hW_pos]) (by linarith [hW_pos]),
              trapProfile_eq_one hηs (by linarith [hqR]) (by linarith [hqR]), mul_one],
          setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]; ring
      linarith
    have hint_v : IntegrableOn
        (fun v : ℝ ↦ ∫ s in (0 : ℝ)..(q : ℝ), g (torusParallelogramMap c v s)) (Ioo 0 W) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun v s ↦ g (torusParallelogramMap c v s))
        (hg_cont.comp (continuous_torusParallelogramMap c)) 0 (q : ℝ)).integrableOn_Ioc.mono_set
        Ioo_subset_Ioc_self
    have hsub_v := setIntegral_mono_set hint_v
      (Filter.Eventually.of_forall fun _ ↦
        intervalIntegral.integral_nonneg hqR.le fun _ _ ↦ hg_nonneg _) hAv_sub.eventuallySubset
    have hAv_const_le := setIntegral_mono_on
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (hint_v.mono_set hAv_sub) measurableSet_Ioo hAv_ge
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)] at hAv_const_le
    have hqW : W * (q : ℝ) = 1 - β := by rw [hW]; field_simp [hqR.ne']
    have hprod : (1 / 144 : ℝ) ≤ ((2 / 3) * W - (1 / 3) * W) * ((1 / 16) * (q : ℝ)) := by
      rw [show ((2 / 3) * W - (1 / 3) * W) * ((1 / 16) * (q : ℝ)) = (1 / 48) * (W * (q : ℝ)) by
        ring, hqW]
      linarith
    linarith
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top volume _)).mpr (hint_ge.trans hint_le)

end ContinuousBumpSeries

private lemma exists_diophantine_block_seq {c : ℝ} (hc : Irrational c)
    {ψ : ℝ → ℝ} (hψ_pos : ∀ t : ℝ, 0 < t → 0 < ψ t) (hψ_tend0 : Tendsto ψ atTop (𝓝 0))
    (hψ_rate : Tendsto (fun t : ℝ ↦ t * Real.sqrt (ψ t)) atTop atTop) :
    ∃ (p : ℕ → ℤ) (q : ℕ → ℕ) (a : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ q n) ∧ (∀ n : ℕ, Int.gcd (p n) (q n) = 1) ∧
      (∀ n : ℕ, 0 < |c - (p n : ℝ) / (q n : ℝ)|) ∧
      (∀ n : ℕ, |c - (p n : ℝ) / (q n : ℝ)| * (q n : ℝ) ^ 2 ≤ 2 / 3) ∧
      (∀ n : ℕ, 0 < a n) ∧ (∀ n : ℕ, a n = Real.sqrt (ψ ((1 / 64 : ℝ) * (q n : ℝ)))) ∧
      (∀ n : ℕ, q n + 1 ≤ q (n + 1)) ∧ (∀ n : ℕ, a n ≤ (1 / 16 : ℝ) ^ n) ∧
      (∀ n : ℕ, a (n + 1) ≤ a n / 16) ∧
      (∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), 2 * a m * (q m : ℝ)) /
        ((1 / 64 : ℝ) * (q (n + 1) : ℝ)) ≤ a (n + 1) / 8) := by
  have hsqrt_ψ_tend0 : Tendsto (fun t : ℝ ↦ Real.sqrt (ψ t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hψ_tend0
  have hchoose_step : ∀ (M_min : ℕ) (eps_a C_bound : ℝ), 0 < eps_a → 0 ≤ C_bound →
      ∃ (p : ℤ) (q : ℕ) (a : ℝ), M_min ≤ q ∧ 1 ≤ q ∧ Int.gcd p q = 1 ∧
        0 < |c - (p : ℝ) / (q : ℝ)| ∧ |c - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 ≤ 2 / 3 ∧
        0 < a ∧ a ≤ eps_a ∧ C_bound / ((1 / 64 : ℝ) * (q : ℝ)) ≤ a ∧
        a = Real.sqrt (ψ ((1 / 64 : ℝ) * (q : ℝ))) := fun M_min eps_a C_bound heps_a _ ↦ by
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      ((hsqrt_ψ_tend0.eventually (gt_mem_nhds heps_a)).and
        ((hψ_rate.eventually_gt_atTop C_bound).and (eventually_gt_atTop 0)))
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (64 * T₀)
    obtain ⟨p, q, hqM, hcop, hpos, hle⟩ :=
      exists_coprime_rat_approx_two_thirds hc (max M_min (max M₀ 1))
    have ht_ge_T₀ : T₀ ≤ (1 / 64 : ℝ) * (q : ℝ) := by
      have : (M₀ : ℝ) ≤ (q : ℝ) :=
        Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hqM)
      linarith
    obtain ⟨ha_lt, hC_lt, ht_pos⟩ := hT₀ ((1 / 64 : ℝ) * (q : ℝ)) ht_ge_T₀
    exact ⟨p, q, Real.sqrt (ψ ((1 / 64 : ℝ) * (q : ℝ))), (le_max_left _ _).trans hqM,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hqM, hcop, hpos, hle,
      Real.sqrt_pos.mpr (hψ_pos _ ht_pos), ha_lt.le,
      (div_le_iff₀ ht_pos).mpr (by linarith [hC_lt]), rfl⟩
  let State := { s : ℤ × ℕ × ℝ × ℝ // 0 < s.2.2.1 }
  let s₀_spec := hchoose_step 1 1 0 zero_lt_one le_rfl
  let s₀ : State :=
    ⟨(s₀_spec.choose, s₀_spec.choose_spec.choose, s₀_spec.choose_spec.choose_spec.choose,
      2 * s₀_spec.choose_spec.choose_spec.choose * (s₀_spec.choose_spec.choose : ℝ)),
      s₀_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1⟩
  let step : ℕ → State → State := fun _ s ↦
    let h := hchoose_step (s.1.2.1 + 1) (s.1.2.2.1 / 16) (8 * |s.1.2.2.2|)
      (div_pos s.2 (by norm_num) : 0 < s.1.2.2.1 / 16)
      (mul_nonneg (by norm_num) (abs_nonneg s.1.2.2.2))
    ⟨(h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
      s.1.2.2.2 + 2 * h.choose_spec.choose_spec.choose * (h.choose_spec.choose : ℝ)),
      h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1⟩
  let seq : ℕ → State := Nat.rec s₀ step
  let p : ℕ → ℤ := fun n ↦ (seq n).1.1; let q : ℕ → ℕ := fun n ↦ (seq n).1.2.1
  let a : ℕ → ℝ := fun n ↦ (seq n).1.2.2.1; let S_cum : ℕ → ℝ := fun n ↦ (seq n).1.2.2.2
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ (seq n).2
  let hstep (n : ℕ) := hchoose_step ((seq n).1.2.1 + 1) ((seq n).1.2.2.1 / 16)
    (8 * |(seq n).1.2.2.2|) (div_pos (seq n).2 (by norm_num) : 0 < (seq n).1.2.2.1 / 16)
    (mul_nonneg (by norm_num) (abs_nonneg (seq n).1.2.2.2))
  have hseq_prop : ∀ n : ℕ, 1 ≤ q n ∧ Int.gcd (p n) (q n) = 1 ∧
      0 < |c - (p n : ℝ) / (q n : ℝ)| ∧ |c - (p n : ℝ) / (q n : ℝ)| * (q n : ℝ) ^ 2 ≤ 2 / 3 ∧
      a n = Real.sqrt (ψ ((1 / 64 : ℝ) * (q n : ℝ))) ∧
      S_cum n = ∑ m ∈ Finset.range (n + 1), 2 * a m * (q m : ℝ) := fun n ↦ by
    induction n with
    | zero =>
      obtain ⟨_, hq1, hcop, hpos, hle, _, _, _, ha_eq⟩ :=
        s₀_spec.choose_spec.choose_spec.choose_spec
      exact ⟨hq1, hcop, hpos, hle, ha_eq, by simp [S_cum, seq, s₀, a, q]⟩
    | succ n ih =>
      obtain ⟨_, hq1, hcop, hpos, hle, _, _, _, ha_eq⟩ :=
        (hstep n).choose_spec.choose_spec.choose_spec
      refine ⟨hq1, hcop, hpos, hle, ha_eq, ?_⟩; rw [Finset.sum_range_succ, ← ih.2.2.2.2.2]
  have ha_succ : ∀ n : ℕ, a (n + 1) ≤ a n / 16 := fun n ↦
    (hstep n).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
  refine ⟨p, q, a, fun n ↦ (hseq_prop n).1, fun n ↦ (hseq_prop n).2.1,
    fun n ↦ (hseq_prop n).2.2.1, fun n ↦ (hseq_prop n).2.2.2.1, ha_pos,
    fun n ↦ (hseq_prop n).2.2.2.2.1,
    fun n ↦ (hstep n).choose_spec.choose_spec.choose_spec.1, ?_, ha_succ, ?_⟩
  · intro n; induction n with
    | zero => exact s₀_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
    | succ n ih =>
      exact (ha_succ n).trans ((div_le_div_of_nonneg_right ih (by norm_num)).trans_eq
        (by rw [pow_succ]; ring))
  · intro n
    have hS_nonneg : 0 ≤ (seq n).1.2.2.2 := by
      change 0 ≤ S_cum n; rw [(hseq_prop n).2.2.2.2.2]
      exact Finset.sum_nonneg fun m _ ↦ by positivity [ha_pos m]
    have hS_eq : 8 * |(seq n).1.2.2.2| = 8 * ∑ m ∈ Finset.range (n + 1), 2 * a m * (q m : ℝ) := by
      rw [abs_of_nonneg hS_nonneg]; exact congrArg (8 * ·) (hseq_prop n).2.2.2.2.2
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8),
      show (∑ m ∈ Finset.range (n + 1), 2 * a m * (q m : ℝ)) /
          ((1 / 64 : ℝ) * (q (n + 1) : ℝ)) * 8 =
        (8 * |(seq n).1.2.2.2|) / ((1 / 64 : ℝ) * (q (n + 1) : ℝ)) by rw [hS_eq]; ring]
    exact (hstep n).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1

/-- **Arbitrarily slow Birkhoff convergence for irrational torus windings**: for every irrational
$c \in \mathbb{R}$, along the linear winding flow $T_t(x, y) = (x + t, y + c t) \pmod{1}$ on
$\mathrm{UnitAddTorus}(\mathrm{Fin}\,2)$ with Haar probability measure, and for every eventually
positive rate $\varphi(t) \to 0$ as $t \to +\infty$, there exists a continuous zero-mean observable
$f : \mathrm{UnitAddTorus}(\mathrm{Fin}\,2) \to \mathbb{R}$ satisfying
$$
  \limsup_{t \to +\infty} \frac{|A(f, t, z)|}{\varphi(t)} = +\infty
$$
for almost every $z \in \mathrm{UnitAddTorus}(\mathrm{Fin}\,2)$. -/
theorem exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage {c : ℝ}
    (hc : Irrational c) {φ : ℝ → ℝ} (hφ_pos : ∀ᶠ t : ℝ in Filter.atTop, 0 < φ t)
    (hφ_lim : Tendsto φ atTop (𝓝 0)) :
    ∃ f : UnitAddTorus (Fin 2) → ℝ, Continuous f ∧ (∫ z : UnitAddTorus (Fin 2), f z = 0) ∧
      ∀ᵐ z : UnitAddTorus (Fin 2), HasSlowBirkhoffRate (torusWindingFlow c) f φ z := by
  let ψ : ℝ → ℝ := fun t ↦ max (φ t) (1 / Real.sqrt t)
  have hψ_pos : ∀ t : ℝ, 0 < t → 0 < ψ t :=
    fun t ht ↦ lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr ht)) (le_max_right _ _)
  have hψ_tend0 : Tendsto ψ atTop (𝓝 0) := by
    simpa only [max_self] using hφ_lim.max (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
  have htψ_lim : Tendsto (fun t : ℝ ↦ t * ψ t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ Real.tendsto_sqrt_atTop
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    rw [show Real.sqrt t = t * (1 / Real.sqrt t) by rw [mul_one_div, Real.div_sqrt]]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have hψ_rate : Tendsto (fun t : ℝ ↦ t * Real.sqrt (ψ t)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ Real.tendsto_sqrt_atTop
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht_pos : 0 < t := by linarith
    have h1t_le_ψ : 1 / t ≤ ψ t :=
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr ht_pos)
        (by nlinarith [Real.mul_self_sqrt ht_pos.le])).trans (le_max_right _ _)
    rw [show Real.sqrt t = t * Real.sqrt (1 / t) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div, Real.div_sqrt]]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1t_le_ψ) ht_pos.le
  obtain ⟨p, q, a, hq1, hcop, _, hβ_le, ha_pos, ha_eq, hq_succ, ha_geom, ha_succ, hS_bound⟩ :=
    exists_diophantine_block_seq hc hψ_pos hψ_tend0 hψ_rate
  let t : ℕ → ℝ := fun n ↦ (1 / 64 : ℝ) * (q n : ℝ)
  have hq_ge_succ : ∀ n : ℕ, n + 1 ≤ q n := fun n ↦ by
    induction n with | zero => exact hq1 0 | succ n ih => have := hq_succ n; omega
  have ha_sum : Summable a := Summable.of_nonneg_of_le (fun n ↦ (ha_pos n).le) ha_geom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let β : ℕ → ℝ := fun n ↦ |c - (p n : ℝ) / (q n : ℝ)| * (q n : ℝ) ^ 2
  let W : ℕ → ℝ := fun n ↦ (1 - β n) / (q n : ℝ)
  have hW_pos : ∀ n : ℕ, 0 < W n := fun n ↦
    div_pos (by have := hβ_le n; dsimp only [β]; linarith) (Nat.cast_pos.mpr (hq1 n))
  have hinj_Ioo : ∀ n : ℕ,
      Set.InjOn (Function.uncurry (torusParallelogramMap c)) (Ioo 0 (W n) ×ˢ Ioo 0 (q n : ℝ)) :=
    fun n ↦ (torusParallelogramMap_injOn (hq1 n) (hcop n)
      (lt_of_le_of_lt (hβ_le n) (by norm_num)) rfl rfl).mono
      (Set.prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self)
  let fn : ℕ → UnitAddTorus (Fin 2) → ℝ := fun n ↦ blockObservable c (W n) (q n) (1 / 256) (a n)
  have hfn_cont : ∀ n : ℕ, Continuous (fn n) := fun n ↦
    continuous_blockObservable (hW_pos n) (hq1 n) (by norm_num) (hinj_Ioo n)
  have hfn_bdd : ∀ n z, |fn n z| ≤ a n := fun n z ↦ abs_blockObservable_le (ha_pos n).le z
  have hfn_mean : ∀ n : ℕ, ∫ z : UnitAddTorus (Fin 2), fn n z = 0 := fun n ↦
    integral_blockObservable_eq_zero (hW_pos n) (hq1 n) (by norm_num) (hinj_Ioo n)
  let f : UnitAddTorus (Fin 2) → ℝ := fun z ↦ ∑' n : ℕ, fn n z
  have hf_cont : Continuous f :=
    continuous_tsum hfn_cont ha_sum fun n z ↦ by rw [Real.norm_eq_abs]; exact hfn_bdd n z
  have hf_bdd_univ : ∀ z : UnitAddTorus (Fin 2), |f z| ≤ ∑' n : ℕ, a n := fun z ↦ by
    have hfn_z : Summable (fun n : ℕ ↦ ‖fn n z‖) :=
      ha_sum.of_norm_bounded fun n ↦ by rw [norm_norm, Real.norm_eq_abs]; exact hfn_bdd n z
    exact (norm_tsum_le_tsum_norm hfn_z).trans
      (Summable.tsum_le_tsum (fun n ↦ by rw [Real.norm_eq_abs]; exact hfn_bdd n z) hfn_z ha_sum)
  have hf_mean : ∫ z : UnitAddTorus (Fin 2), f z = 0 := by
    have hnorm_sum : Summable (fun n : ℕ ↦ ∫ z : UnitAddTorus (Fin 2), ‖fn n z‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
        (integral_mono ((hfn_cont n).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const (a n))
          (fun z ↦ by rw [Real.norm_eq_abs]; exact hfn_bdd n z)).trans_eq (by simp)) ha_sum
    dsimp only [f]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun n ↦ (hfn_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hnorm_sum]; simp [hfn_mean]
  let E : ℕ → Set (UnitAddTorus (Fin 2)) := fun k ↦ coreParallelogramSet c (W (k + 1)) (q (k + 1))
  let B_lim : Set (UnitAddTorus (Fin 2)) := ⋂ N : ℕ, ⋃ k ∈ Ici N, E k
  have hB_pos : 0 < volume B_lim := by
    let U : ℕ → Set (UnitAddTorus (Fin 2)) := fun N ↦ ⋃ k ∈ Ici N, E k
    have hU_anti : Antitone U := fun m n hmn ↦
      Set.biUnion_mono (Set.Ici_subset_Ici.mpr hmn) fun _ _ ↦ Subset.rfl
    have hU_ge : ∀ N : ℕ, ENNReal.ofReal (1 / 144) ≤ volume (U N) := fun N ↦
      (volume_coreParallelogramSet_ge (hq1 (N + 1)) (hβ_le (N + 1)) rfl (hinj_Ioo (N + 1))).trans
        (measure_mono (Set.subset_biUnion_of_mem (u := E) (mem_Ici.mpr le_rfl)))
    rw [hU_anti.measure_iInter (fun N ↦ (MeasurableSet.biUnion (to_countable (Ici N)) fun k _ ↦
      measurableSet_coreParallelogramSet _ _ _).nullMeasurableSet) ⟨0, measure_ne_top volume _⟩]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) (le_iInf hU_ge)
  have hB_slow : ∀ z ∈ B_lim, HasSlowBirkhoffRate (torusWindingFlow c) f ψ z := fun z hz ↦ by
    obtain ⟨r, hr_mono, hr_mem⟩ := extraction_of_frequently_atTop
      (by simpa [B_lim, Filter.frequently_atTop] using hz : ∃ᶠ k : ℕ in atTop, z ∈ E k)
    let t_sub : ℕ → ℝ := fun k ↦ t (r k + 1)
    have ht_sub_lim : Tendsto t_sub atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_)
        ((tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 64)).comp
          (tendsto_add_atTop_nat 1))
      dsimp only [t_sub, t, Function.comp_def]; push_cast
      have h1 : (k + 1 : ℝ) ≤ (q (r k + 1) : ℝ) := by
        exact_mod_cast (Nat.add_le_add_right (hr_mono.id_le k) 1).trans
          ((Nat.le_succ (r k + 1)).trans (hq_ge_succ (r k + 1)))
      nlinarith
    have hquot_lim : Tendsto
        (fun k : ℕ ↦ |MeasureTheory.flowBirkhoffAverage (torusWindingFlow c) f (t_sub k) z| /
          ψ (t_sub k)) atTop atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_)
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16)).const_mul_atTop
          (by norm_num : (0 : ℝ) < 3 / 4))
      let n : ℕ := r k + 1; have ht_pos : 0 < t n := by dsimp only [t]; have := hq1 n; positivity
      let μ_I : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (t n))
      have hflow_cont : Continuous (fun u : ℝ ↦ torusWindingFlow c u z) :=
        continuous_pi fun i ↦ by
          simp only [torusWindingFlow_apply]
          exact ((AddCircle.continuous_mk' 1).comp
            (continuous_id.mul continuous_const)).add continuous_const
      have hg_int : ∀ m : ℕ, Integrable (fun u : ℝ ↦ fn m (torusWindingFlow c u z)) μ_I :=
        fun m ↦ ((hfn_cont m).comp hflow_cont).integrableOn_Ioc
      have hg_norm_sum : Summable (fun m : ℕ ↦ ∫ u : ℝ, ‖fn m (torusWindingFlow c u z)‖ ∂μ_I) :=
        Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦
          (integral_mono (hg_int m).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (fun u ↦ by rw [Real.norm_eq_abs]; exact hfn_bdd m _)).trans_eq (by
              rw [integral_const, Measure.real, Measure.restrict_apply_univ, ← Measure.real_def,
                Real.volume_real_Ioc_of_le ht_pos.le, smul_eq_mul]; ring))
          (ha_sum.mul_right (t n))
      have havg_tsum : MeasureTheory.flowBirkhoffAverage (torusWindingFlow c) f (t n) z =
          ∑' m : ℕ, MeasureTheory.flowBirkhoffAverage (torusWindingFlow c) (fn m) (t n) z := by
        simp only [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
          intervalIntegral.integral_of_le ht_pos.le, smul_eq_mul]
        rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_norm_sum,
          tsum_mul_left]
      let g_avg : ℕ → ℝ := fun m ↦
        MeasureTheory.flowBirkhoffAverage (torusWindingFlow c) (fn m) (t n) z
      have hg_avg_le : ∀ m : ℕ, |g_avg m| ≤ a m := fun m ↦ by
        simp only [g_avg, MeasureTheory.flowBirkhoffAverage_def,
          MeasureTheory.flowOrbitalIntegral_def, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr ht_pos)]
        have hint_le := intervalIntegral_abs_le_const
          (g := fun u ↦ fn m (torusWindingFlow c u z)) (fun u ↦ hfn_bdd m _) ht_pos.le
        rw [sub_zero] at hint_le
        exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ht_pos.le)).trans_eq
          (by field_simp [ht_pos.ne'])
      have hg_avg_sum : Summable g_avg :=
        ha_sum.of_norm_bounded fun m ↦ by rw [Real.norm_eq_abs]; exact hg_avg_le m
      have hsplit : ∑' m : ℕ, g_avg m =
          (∑ m ∈ Finset.range (r k + 1), g_avg m) + g_avg n + ∑' j : ℕ, g_avg (j + (n + 1)) := by
        rw [← hg_avg_sum.sum_add_tsum_nat_add (n + 1)]; dsimp only [n]; rw [Finset.sum_range_succ]
      have hgn_eq : g_avg n = a n :=
        blockObservable_birkhoffAverage_eq_of_mem_core (hW_pos n) (hq1 n) (hinj_Ioo n) (hr_mem k)
      have hinit_le : |∑ m ∈ Finset.range (r k + 1), g_avg m| ≤ a n / 8 := by
        calc |∑ m ∈ Finset.range (r k + 1), g_avg m|
            ≤ ∑ m ∈ Finset.range (r k + 1), |g_avg m| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.range (r k + 1), (2 * a m * (q m : ℝ)) / t n :=
              Finset.sum_le_sum fun m _ ↦ by
                dsimp only [g_avg]
                rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
                  smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht_pos), inv_mul_eq_div]
                exact div_le_div_of_nonneg_right (abs_integral_blockObservable_le (hq1 m) (hcop m)
                  (lt_of_le_of_lt (hβ_le m) (by norm_num)) rfl rfl (hW_pos m)
                  (by norm_num) (ha_pos m).le z ht_pos.le) ht_pos.le
          _ = (∑ m ∈ Finset.range (r k + 1), 2 * a m * (q m : ℝ)) / t n :=
              (Finset.sum_div _ _ _).symm
          _ ≤ a n / 8 := hS_bound (r k)
      have htail_le : |∑' j : ℕ, g_avg (j + (n + 1))| ≤ a n / 8 := by
        have htail_sum := hg_avg_sum.comp_injective (add_left_injective (n + 1))
        have hgeom_bdd : ∀ j : ℕ, a (j + (n + 1)) ≤ (1 / 16 : ℝ) ^ j * (a n / 16) := fun j ↦ by
          induction j with
          | zero => simpa using ha_succ n
          | succ j ih =>
            exact (by convert ha_succ (j + (n + 1)) using 2; omega :
              a (j + 1 + (n + 1)) ≤ a (j + (n + 1)) / 16).trans
                ((div_le_div_of_nonneg_right ih (by norm_num)).trans_eq (by rw [pow_succ]; ring))
        calc |∑' j : ℕ, g_avg (j + (n + 1))|
            ≤ ∑' j : ℕ, ‖g_avg (j + (n + 1))‖ := norm_tsum_le_tsum_norm htail_sum.norm
          _ ≤ ∑' j : ℕ, ((1 / 16 : ℝ) ^ j * (a n / 16)) := Summable.tsum_le_tsum
              (fun j ↦ by rw [Real.norm_eq_abs]; exact (hg_avg_le _).trans (hgeom_bdd j))
              htail_sum.norm
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
          _ = (1 - (1 / 16 : ℝ))⁻¹ * (a n / 16) := by
              rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ ≤ a n / 8 := by linarith [ha_pos n]
      have havg_ge : (3 / 4 : ℝ) * a n ≤
          |MeasureTheory.flowBirkhoffAverage (torusWindingFlow c) f (t n) z| := by
        have h1 := abs_add_le (∑' m : ℕ, g_avg m)
          (-(∑ m ∈ Finset.range (r k + 1), g_avg m) - ∑' j : ℕ, g_avg (j + (n + 1)))
        rw [show (∑' m : ℕ, g_avg m) + (-(∑ m ∈ Finset.range (r k + 1), g_avg m) -
            ∑' j : ℕ, g_avg (j + (n + 1))) = g_avg n by linarith [hsplit],
          hgn_eq, abs_of_pos (ha_pos n), ← havg_tsum] at h1
        have h3 := abs_sub (-(∑ m ∈ Finset.range (r k + 1), g_avg m))
          (∑' j : ℕ, g_avg (j + (n + 1)))
        rw [abs_neg] at h3; linarith
      have hψ_eq : ψ (t n) = a n ^ 2 := by rw [ha_eq n, Real.sq_sqrt (hψ_pos (t n) ht_pos).le]
      calc (3 / 4 : ℝ) * (16 : ℝ) ^ k
          ≤ (3 / 4 : ℝ) * (16 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
              (Nat.le_add_right_of_le (hr_mono.id_le k))) (by norm_num)
        _ = (3 / 4 : ℝ) / ((1 / 16 : ℝ) ^ n) := by rw [one_div, inv_pow, div_inv_eq_mul]
        _ ≤ (3 / 4 : ℝ) / a n := div_le_div_of_nonneg_left (by norm_num) (ha_pos n) (ha_geom n)
        _ = ((3 / 4 : ℝ) * a n) / (a n ^ 2) := by field_simp [(ha_pos n).ne']
        _ ≤ |MeasureTheory.flowBirkhoffAverage (torusWindingFlow c) f (t n) z| / ψ (t n) := by
            rw [hψ_eq]; exact div_le_div_of_nonneg_right havg_ge (by positivity)
    exact hasSlowBirkhoffRate_of_tendsto_seq ht_sub_lim hquot_lim
  exact ⟨f, hf_cont, hf_mean, (ae_hasSlowBirkhoffRate_of_ergodic
    (fun _ _ _ _ z ↦ torusWindingFlow_add c _ _ z) (measurable_torusWindingFlow c)
    (isErgodicSemiflow_torusWindingFlow hc) hf_cont.measurable hf_bdd_univ hψ_pos htψ_lim
    hB_pos hB_slow).mono fun z hz ↦ hasSlowBirkhoffRate_of_le hφ_pos
      (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _) hz⟩

/-- Specialization of `exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage` to rates
converging to zero from the right ($\varphi(t) \to +0$ as $t \to +\infty$). -/
theorem exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage_nhdsGT {c : ℝ}
    (hc : Irrational c) {φ : ℝ → ℝ} (hφ : Tendsto φ atTop (𝓝[>] 0)) :
    ∃ f : UnitAddTorus (Fin 2) → ℝ, Continuous f ∧ (∫ z : UnitAddTorus (Fin 2), f z = 0) ∧
      ∀ᵐ z : UnitAddTorus (Fin 2), HasSlowBirkhoffRate (torusWindingFlow c) f φ z :=
  exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage hc
    (tendsto_nhdsWithin_iff.mp hφ).2 (tendsto_nhdsWithin_iff.mp hφ).1

/-- Concrete non-vacuity witness for Theorem 5.1: along the irrational torus winding of slope
$\sqrt{2}$ and the eventually-positive logarithmic rate $\varphi(t) = 1 / \log t \to +0$,
there exists a continuous zero-mean observable on `UnitAddTorus (Fin 2)` with slow Birkhoff
convergence almost everywhere. -/
theorem exists_continuous_zeroMean_torusWinding_slow_witness :
    ∃ f : UnitAddTorus (Fin 2) → ℝ, Continuous f ∧ (∫ z : UnitAddTorus (Fin 2), f z = 0) ∧
      ∀ᵐ z : UnitAddTorus (Fin 2),
        HasSlowBirkhoffRate (torusWindingFlow (Real.sqrt 2)) f (fun t ↦ 1 / Real.log t) z := by
  refine exists_continuous_zeroMean_torusWinding_slow_birkhoffAverage irrational_sqrt_two ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact one_div_pos.mpr (Real.log_pos ht)
  · exact tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

end Papers.arxiv_2601_21404
