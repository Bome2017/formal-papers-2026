module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19754.Defs
public import Papers.arxiv_2607_19754.UpperEnvelopeGraph

/-!
# Strict-Face Covering, Boundary-Ray Existence, and 2D Polyhedron Dichotomy

Continues `UpperEnvelopeGraph` with the face-covering theorem, boundary-ray theorem, and
2D closed convex polyhedron extreme-point / parallel-strip dichotomy for Section 4.
-/

namespace Papers.arxiv_2607_19754

/-! ## Strict-Face Covering and Boundary-Ray Existence -/

/-- Every `(x₀, y₀) ∈ ℝ²` belongs to the closed upper-envelope cell of some strict face
`b₀ ∈ StrictFace B`. -/
public theorem exists_strictFace_mem_cell {B : Finset Point3} (hB : B.Nonempty) (x₀ y₀ : ℝ) :
    ∃ b₀ : StrictFace B, ∀ w ∈ B, dualPlaneEval w x₀ y₀ ≤ dualPlaneEval b₀.1 x₀ y₀ := by
  classical
  -- Find a direction `(dx, dy)` not parallel to any `(b₁ 0 - b₂ 0, b₁ 1 - b₂ 1) ≠ (0, 0)`.
  let pairs := (B ×ˢ B).filter (fun p ↦ p.1 0 ≠ p.2 0 ∨ p.1 1 ≠ p.2 1)
  -- Pick `m : ℝ` not equal to any `-(p.1 0 - p.2 0) / (p.1 1 - p.2 1)` for `p ∈ pairs`.
  let bad : Finset ℝ := pairs.image (fun p ↦ -(p.1 0 - p.2 0) / (p.1 1 - p.2 1))
  let m : ℝ := (if h : bad.Nonempty then bad.max' h else 0) + 1
  have hm_not : ∀ p ∈ pairs, (p.1 0 - p.2 0) + m * (p.1 1 - p.2 1) ≠ 0 := by
    intro p hp heq
    have hmem : p ∈ B ×ˢ B ∧ (p.1 0 ≠ p.2 0 ∨ p.1 1 ≠ p.2 1) := Finset.mem_filter.mp hp
    by_cases h1 : p.1 1 - p.2 1 = 0
    · rw [h1, mul_zero, add_zero] at heq
      rcases hmem.2 with h0 | h1'
      · exact h0 (sub_eq_zero.mp heq)
      · exact h1' (sub_eq_zero.mp h1)
    · have hm_eq : m = -(p.1 0 - p.2 0) / (p.1 1 - p.2 1) := by
        rw [eq_div_iff h1]; linarith
      have hbad : m ∈ bad := Finset.mem_image.mpr ⟨p, hp, hm_eq.symm⟩
      have hne_bad : bad.Nonempty := ⟨m, hbad⟩
      have hle := Finset.le_max' bad m hbad
      simp only [m, hne_bad, ↓reduceDIte] at hle
      linarith
  -- Along `(x₀ + t, y₀ + m * t)`, pairs with distinct `(x, y)` agree at most at one `t`.
  let badT : Finset ℝ := pairs.image (fun p ↦
    -(dualPlaneEval p.1 x₀ y₀ - dualPlaneEval p.2 x₀ y₀) /
      ((p.1 0 - p.2 0) + m * (p.1 1 - p.2 1)))
  -- For every `k : ℕ`, let `t_k = 1 / (k + M)` avoiding `badT`; simpler: pick `ε > 0` below all
  -- positive elements of `badT`!
  let posBadT : Finset ℝ := badT.filter (fun t ↦ 0 < t)
  let ε : ℝ := if h : posBadT.Nonempty then (posBadT.min' h) / 2 else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · have hmin := Finset.min'_mem posBadT h
      have hpos : 0 < posBadT.min' h := (Finset.mem_filter.mp hmin).2
      linarith
    · norm_num
  have hno_tie : ∀ t : ℝ, 0 < t → t ≤ ε → ∀ p ∈ pairs,
      dualPlaneEval p.1 (x₀ + t) (y₀ + m * t) ≠ dualPlaneEval p.2 (x₀ + t) (y₀ + m * t) := by
    intro t ht0 hte p hp heq
    have hdiff : dualPlaneEval p.1 (x₀ + t) (y₀ + m * t) -
        dualPlaneEval p.2 (x₀ + t) (y₀ + m * t) =
        (dualPlaneEval p.1 x₀ y₀ - dualPlaneEval p.2 x₀ y₀) +
        t * ((p.1 0 - p.2 0) + m * (p.1 1 - p.2 1)) := by
      simp only [dualPlaneEval_eq]; ring
    have hden := hm_not p hp
    have ht_eq : t = -(dualPlaneEval p.1 x₀ y₀ - dualPlaneEval p.2 x₀ y₀) /
        ((p.1 0 - p.2 0) + m * (p.1 1 - p.2 1)) := by
      rw [eq_div_iff hden]; linarith
    have ht_bad : t ∈ posBadT := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨p, hp, ht_eq.symm⟩, ht0⟩
    have hne_pos : posBadT.Nonempty := ⟨t, ht_bad⟩
    have hle := Finset.min'_le posBadT t ht_bad
    have hpos_min : 0 < posBadT.min' hne_pos :=
      (Finset.mem_filter.mp (Finset.min'_mem posBadT hne_pos)).2
    simp only [ε, hne_pos, ↓reduceDIte] at hte
    linarith
  -- At `t = ε`, there is a unique maximizer `b₀ ∈ B` of `dualPlaneEval b (x₀ + ε) (y₀ + m * ε)`.
  rcases B.exists_max_image (fun b ↦ dualPlaneEval b (x₀ + ε) (y₀ + m * ε)) hB with
    ⟨b₀, hb₀B, hb₀_max⟩
  -- For EVERY `t ∈ (0, ε]` and `w ∈ B \ {b₀}`, `w*(x₀ + t, y₀ + m*t) < b₀*(x₀ + t, y₀ + m*t)`!
  have hstrict_on : ∀ w ∈ B, w ≠ b₀ → ∀ t : ℝ, 0 < t → t ≤ ε →
      dualPlaneEval w (x₀ + t) (y₀ + m * t) < dualPlaneEval b₀ (x₀ + t) (y₀ + m * t) := by
    intro w hwB hwne t ht0 hte
    have hne_at : ∀ s : ℝ, 0 < s → s ≤ ε →
        dualPlaneEval w (x₀ + s) (y₀ + m * s) ≠ dualPlaneEval b₀ (x₀ + s) (y₀ + m * s) := by
      intro s hs0 hse
      by_cases hxy : w 0 ≠ b₀ 0 ∨ w 1 ≠ b₀ 1
      · exact hno_tie s hs0 hse (w, b₀) (Finset.mem_filter.mpr ⟨Finset.mk_mem_product hwB hb₀B,
        hxy⟩)
      · push Not at hxy
        intro heq
        simp only [dualPlaneEval_eq, hxy.1, hxy.2] at heq
        apply hwne; apply point3_ext
        · exact hxy.1
        · exact hxy.2
        · linarith
    have hlt_eps : dualPlaneEval w (x₀ + ε) (y₀ + m * ε) <
        dualPlaneEval b₀ (x₀ + ε) (y₀ + m * ε) :=
      lt_of_le_of_ne (hb₀_max w hwB) (hne_at ε hε_pos le_rfl)
    -- The difference `f(s) = w*(x₀+s, y₀+ms) - b₀*(x₀+s, y₀+ms)` is affine, `< 0` at `ε`,
    -- and never `0` on `(0, ε]`; hence `< 0` at `t`!
    by_contra hge
    push Not at hge
    have hgt : dualPlaneEval b₀ (x₀ + t) (y₀ + m * t) <
        dualPlaneEval w (x₀ + t) (y₀ + m * t) :=
      lt_of_le_of_ne hge (hne_at t ht0 hte).symm
    let f : ℝ → ℝ := fun s ↦
      dualPlaneEval w (x₀ + s) (y₀ + m * s) - dualPlaneEval b₀ (x₀ + s) (y₀ + m * s)
    have hft : 0 < f t := sub_pos.mpr hgt
    have hfε : f ε < 0 := sub_neg.mpr hlt_eps
    have hf_aff : ∀ s : ℝ, f s = f t + ((s - t) / (ε - t)) * (f ε - f t) := by
      intro s
      have hne_εt : ε - t ≠ 0 := by
        intro h0; have : t = ε := by linarith
        subst this; linarith
      simp only [f, dualPlaneEval_eq]
      field_simp [hne_εt]; ring
    let s₀ : ℝ := t + (-f t / (f ε - f t)) * (ε - t)
    have hden_neg : f ε - f t < 0 := by linarith
    have hfrac_pos : 0 < -f t / (f ε - f t) := div_pos_of_neg_of_neg (by linarith) hden_neg
    have hfrac_lt1 : -f t / (f ε - f t) < 1 := by
      rw [div_lt_one_of_neg hden_neg]; linarith
    have hlt_tε : t < ε := lt_of_le_of_ne hte (fun h ↦ by subst h; linarith)
    have hs₀_gt : t < s₀ := by
      dsimp only [s₀]; nlinarith
    have hs₀_lt : s₀ < ε := by
      dsimp only [s₀]; nlinarith
    have hfs₀ : f s₀ = 0 := by
      rw [hf_aff s₀]
      have hne_εt : ε - t ≠ 0 := by linarith
      dsimp only [s₀]
      field_simp [hne_εt, hden_neg.ne]; ring
    exact hne_at s₀ (ht0.trans hs₀_gt) hs₀_lt.le (sub_eq_zero.mp hfs₀)
  refine ⟨⟨b₀, hb₀B, x₀ + ε, y₀ +
    m * ε, fun w hwB hwne ↦ hstrict_on w hwB hwne ε hε_pos le_rfl⟩, ?_⟩
  -- Take `t → 0⁺` to conclude `w*(x₀, y₀) ≤ b₀*(x₀, y₀)`.
  intro w hwB
  by_cases hwne : w = b₀
  · rw [hwne]
  · by_contra hgt
    push Not at hgt
    let Δ : ℝ := dualPlaneEval w x₀ y₀ - dualPlaneEval b₀ x₀ y₀
    have hΔ : 0 < Δ := sub_pos.mpr hgt
    let slope : ℝ := (w 0 - b₀ 0) + m * (w 1 - b₀ 1)
    let t : ℝ := min ε (Δ / (2 * (|slope| + 1)))
    have ht0 : 0 < t := lt_min hε_pos (by positivity)
    have hte : t ≤ ε := min_le_left _ _
    have hlt := hstrict_on w hwB hwne t ht0 hte
    have hdiff : dualPlaneEval w (x₀ + t) (y₀ + m * t) -
        dualPlaneEval b₀ (x₀ + t) (y₀ + m * t) = Δ + t * slope := by
      simp only [Δ, slope, dualPlaneEval_eq]; ring
    have ht_le : t ≤ Δ / (2 * (|slope| + 1)) := min_le_right _ _
    have h1 : |slope| ≤ |slope| + 1 := by linarith
    have h2 : -slope ≤ |slope| + 1 := by linarith [neg_le_abs slope]
    have h3 : t * (|slope| + 1) ≤ Δ / 2 := by
      have hpos' : (0 : ℝ) < |slope| + 1 := by positivity
      calc t * (|slope| + 1)
          ≤ (Δ / (2 * (|slope| + 1))) * (|slope| + 1) := by gcongr
        _ = Δ / 2 := by field_simp [hpos'.ne']
    nlinarith

/-- If `(x*, y*)` lies on the boundary of the closed upper-envelope cell of a strict face
`b₀ ∈ StrictFace B` (i.e. some other `w ∈ B` ties `b₀` at `(x*, y*)`), then `(x*, y*)` lies on
a boundary ray of an active edge `G.Adj b₀ b₁` of `upperEnvelopeGraph B`. -/
public theorem exists_adj_edge_of_boundary {B : Finset Point3} (b₀ : StrictFace B)
    (x₀ y₀ : ℝ)
    (hcell : ∀ w ∈ B, dualPlaneEval w x₀ y₀ ≤ dualPlaneEval b₀.1 x₀ y₀)
    (htie : ∃ w ∈ B, w ≠ b₀.1 ∧ dualPlaneEval w x₀ y₀ = dualPlaneEval b₀.1 x₀ y₀) :
    ∃ (b₁ : StrictFace B), (upperEnvelopeGraph B).Adj b₀ b₁ ∧
      dualPlaneEval b₀.1 x₀ y₀ = dualPlaneEval b₁.1 x₀ y₀ ∧
      ∃ (dx dy : ℝ), (dx ≠ 0 ∨ dy ≠ 0) ∧
        (∀ t : ℝ, dualPlaneEval b₀.1 (x₀ + t * dx) (y₀ + t * dy) =
          dualPlaneEval b₁.1 (x₀ + t * dx) (y₀ + t * dy)) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
          ∀ w : StrictFace B, w ≠ b₀ → w ≠ b₁ →
            dualPlaneEval w.1 (x₀ + t * dx) (y₀ + t * dy) <
              dualPlaneEval b₀.1 (x₀ + t * dx) (y₀ + t * dy) := by
  classical
  rcases b₀.2 with ⟨hb₀B, xin, yin, hin⟩
  let vx : ℝ := xin - x₀
  let vy : ℝ := yin - y₀
  let Btight := B.filter (fun w ↦ w ≠ b₀.1 ∧ dualPlaneEval w x₀ y₀ = dualPlaneEval b₀.1 x₀ y₀)
  have hBtight_ne : Btight.Nonempty := by
    rcases htie with ⟨w, hwB, hwne, hweq⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨hwB, hwne, hweq⟩⟩
  have hdot_neg : ∀ w ∈ Btight, (w 0 - b₀.1 0) * vx + (w 1 - b₀.1 1) * vy < 0 := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwB, hwne, hweq⟩
    have hlt := hin w hwB hwne
    have hident : (w 0 - b₀.1 0) * vx + (w 1 - b₀.1 1) * vy =
        (dualPlaneEval w xin yin - dualPlaneEval b₀.1 xin yin) -
        (dualPlaneEval w x₀ y₀ - dualPlaneEval b₀.1 x₀ y₀) := by
      simp only [vx, vy, dualPlaneEval_eq]; ring
    linarith
  rcases hBtight_ne with ⟨w₀, hw₀⟩
  let d0x : ℝ := -(w₀ 1 - b₀.1 1)
  let d0y : ℝ := w₀ 0 - b₀.1 0
  have hdet0 : d0x * vy - d0y * vx > 0 := by
    have h := hdot_neg w₀ hw₀
    dsimp only [d0x, d0y]; linarith
  let tVal : Point3 → ℝ := fun w ↦
    -((w 0 - b₀.1 0) * d0x + (w 1 - b₀.1 1) * d0y) /
      ((w 0 - b₀.1 0) * vx + (w 1 - b₀.1 1) * vy)
  rcases Btight.exists_max_image tVal ⟨w₀, hw₀⟩ with ⟨wStar, hwStar, hwStar_max⟩
  let tStar := tVal wStar
  let dx : ℝ := d0x + tStar * vx
  let dy : ℝ := d0y + tStar * vy
  have hdet_d : dx * vy - dy * vx = d0x * vy - d0y * vx := by
    dsimp only [dx, dy]; ring
  have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h; push Not at h
    rw [h.1, h.2] at hdet_d; linarith
  have hdot_d_le : ∀ w ∈ Btight, (w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy ≤ 0 := by
    intro w hw
    have hneg := hdot_neg w hw
    have hle : tVal w ≤ tStar := hwStar_max w hw
    have hmul : tStar * ((w 0 - b₀.1 0) * vx + (w 1 - b₀.1 1) * vy) ≤
        tVal w * ((w 0 - b₀.1 0) * vx + (w 1 - b₀.1 1) * vy) :=
      mul_le_mul_of_nonpos_right hle hneg.le
    have hcancel : tVal w * ((w 0 - b₀.1 0) * vx + (w 1 - b₀.1 1) * vy) =
        -((w 0 - b₀.1 0) * d0x + (w 1 - b₀.1 1) * d0y) := by
      dsimp only [tVal]; field_simp [hneg.ne]
    have hexpand : (w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy =
        ((w 0 - b₀.1 0) * d0x + (w 1 - b₀.1 1) * d0y) +
        tStar * ((w 0 - b₀.1 0) * vx + (w 1 - b₀.1 1) * vy) := by
      dsimp only [dx, dy]; ring
    linarith
  have hdot_wStar : (wStar 0 - b₀.1 0) * dx + (wStar 1 - b₀.1 1) * dy = 0 := by
    have hneg := hdot_neg wStar hwStar
    dsimp only [dx, dy, tStar, tVal]
    field_simp [hneg.ne]; ring
  -- Outward normal `n = (dy, -dx)` satisfies `n · d = 0` and `n · v_in = -(dx*vy - dy*vx) < 0`.
  let nx : ℝ := dy
  let ny : ℝ := -dx
  have hn_dot_v : nx * vx + ny * vy < 0 := by dsimp only [nx, ny]; linarith
  let Bray := Btight.filter (fun w ↦ (w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy = 0)
  have hBray_ne : Bray.Nonempty := ⟨wStar, Finset.mem_filter.mpr ⟨hwStar, hdot_wStar⟩⟩
  let cVal : Point3 → ℝ := fun w ↦
    ((w 0 - b₀.1 0) * vx + (w 1 - b₀.1 1) * vy) / (nx * vx + ny * vy)
  have hcVal_prop : ∀ w ∈ Bray, 0 < cVal w ∧
      w 0 - b₀.1 0 = cVal w * nx ∧ w 1 - b₀.1 1 = cVal w * ny := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwT, hwd⟩
    have hneg := hdot_neg w hwT
    have hcpos : 0 < cVal w := div_pos_of_neg_of_neg hneg hn_dot_v
    have h0 : w 0 - b₀.1 0 = cVal w * nx := by
      dsimp only [cVal, nx, ny] at hwd ⊢
      rw [div_mul_eq_mul_div, eq_div_iff hn_dot_v.ne]
      linear_combination -vy * hwd
    have h1 : w 1 - b₀.1 1 = cVal w * ny := by
      dsimp only [cVal, nx, ny] at hwd ⊢
      rw [div_mul_eq_mul_div, eq_div_iff hn_dot_v.ne]
      linear_combination vx * hwd
    exact ⟨hcpos, h0, h1⟩
  rcases Bray.exists_max_image cVal hBray_ne with ⟨b₁, hb₁Ray, hb₁_max⟩
  have hb₁Tight : b₁ ∈ Btight := (Finset.mem_filter.mp hb₁Ray).1
  have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp hb₁Tight).1
  have hb₁_ne : b₁ ≠ b₀.1 := (Finset.mem_filter.mp hb₁Tight).2.1
  have hb₁_eq0 : dualPlaneEval b₁ x₀ y₀ = dualPlaneEval b₀.1 x₀ y₀ :=
    (Finset.mem_filter.mp hb₁Tight).2.2
  have hb₁_c := hcVal_prop b₁ hb₁Ray
  -- Any `w ∈ Bray` with `w ≠ b₁` has `cVal w < cVal b₁`, hence is a strict convex combination of
  -- `b₀` and `b₁`, so `¬ IsStrictFace B w`.
  have hBray_not_strict : ∀ w ∈ Bray, w ≠ b₁ → ¬ IsStrictFace B w := by
    intro w hw hwne hsf
    have hwc := hcVal_prop w hw
    have hle : cVal w ≤ cVal b₁ := hb₁_max w hw
    have hlt : cVal w < cVal b₁ := by
      refine lt_of_le_of_ne hle (fun heq ↦ hwne ?_)
      have hweq0 : dualPlaneEval w x₀ y₀ = dualPlaneEval b₀.1 x₀ y₀ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2
      have hx_eq : w 0 = b₁ 0 := by
        have h1 := hwc.2.1; have h2 := hb₁_c.2.1; rw [heq] at h1; linarith
      have hy_eq : w 1 = b₁ 1 := by
        have h1 := hwc.2.2; have h2 := hb₁_c.2.2; rw [heq] at h1; linarith
      apply point3_ext hx_eq hy_eq
      simp only [dualPlaneEval_eq, hx_eq, hy_eq] at hweq0 hb₁_eq0
      linarith
    let lam : ℝ := cVal w / cVal b₁
    have hlam0 : 0 < lam := div_pos hwc.1 hb₁_c.1
    have hlam1 : lam < 1 := (div_lt_one hb₁_c.1).mpr hlt
    have hweq0 : dualPlaneEval w x₀ y₀ = dualPlaneEval b₀.1 x₀ y₀ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2
    have hconv : ∀ x y : ℝ, dualPlaneEval w x y =
        (1 - lam) * dualPlaneEval b₀.1 x y + lam * dualPlaneEval b₁ x y := by
      intro x y
      have h0 : w 0 - b₀.1 0 = lam * (b₁ 0 - b₀.1 0) := by
        rw [hwc.2.1, hb₁_c.2.1]; dsimp only [lam]; field_simp [hb₁_c.1.ne']
      have h1 : w 1 - b₀.1 1 = lam * (b₁ 1 - b₀.1 1) := by
        rw [hwc.2.2, hb₁_c.2.2]; dsimp only [lam]; field_simp [hb₁_c.1.ne']
      have h2 : (dualPlaneEval w x y - dualPlaneEval b₀.1 x y) =
          lam * (dualPlaneEval b₁ x y - dualPlaneEval b₀.1 x y) := by
        have hrel : ∀ u : Point3, dualPlaneEval u x y - dualPlaneEval b₀.1 x y =
            (dualPlaneEval u x₀ y₀ - dualPlaneEval b₀.1 x₀ y₀) +
            (u 0 - b₀.1 0) * (x - x₀) + (u 1 - b₀.1 1) * (y - y₀) := by
          intro u; simp only [dualPlaneEval_eq]; ring
        rw [hrel w, hrel b₁, hweq0, hb₁_eq0, h0, h1]; ring
      linarith
    rcases hsf with ⟨_, xw, yw, hstrict⟩
    have hw_ne0 : w ≠ b₀.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
    have hlt0 := hstrict b₀.1 hb₀B hw_ne0.symm
    have hlt1 := hstrict b₁ hb₁B hwne.symm
    have hcw := hconv xw yw
    nlinarith
  -- Choose `ε > 0` small enough that all `w ∈ B \ Btight` stay strictly below `b₀` on `(0, ε]`.
  obtain ⟨ε, hε_pos, hstrict_off_ray⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, 0 < t → t ≤ ε → ∀ w ∈ B, w ≠ b₀.1 → w ∉ Bray →
        dualPlaneEval w (x₀ + t * dx) (y₀ + t * dy) <
          dualPlaneEval b₀.1 (x₀ + t * dx) (y₀ + t * dy) := by
    let Bloose := B.filter (fun w ↦ w ≠ b₀.1 ∧ dualPlaneEval w x₀ y₀ < dualPlaneEval b₀.1 x₀ y₀)
    let epsOf : Point3 → ℝ := fun w ↦
      (dualPlaneEval b₀.1 x₀ y₀ - dualPlaneEval w x₀ y₀) /
        (2 * (|(w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy| + 1))
    let ε : ℝ := if h : Bloose.Nonempty then (Bloose.image epsOf).min' (h.image _) else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with h
      · have hmem := Finset.min'_mem (Bloose.image epsOf) (h.image _)
        rcases Finset.mem_image.mp hmem with ⟨w, hw, heq⟩
        rw [← heq]
        have hlt := (Finset.mem_filter.mp hw).2.2
        dsimp only [epsOf]; positivity
      · norm_num
    refine ⟨ε, hε_pos, fun t ht0 hte w hwB hwne hwNotRay ↦ ?_⟩
    have hexp : dualPlaneEval w (x₀ + t * dx) (y₀ + t * dy) -
        dualPlaneEval b₀.1 (x₀ + t * dx) (y₀ + t * dy) =
        (dualPlaneEval w x₀ y₀ - dualPlaneEval b₀.1 x₀ y₀) +
        t * ((w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy) := by
      simp only [dualPlaneEval_eq]; ring
    rcases lt_or_eq_of_le (hcell w hwB) with hlt0 | heq0
    · have hwL : w ∈ Bloose := Finset.mem_filter.mpr ⟨hwB, hwne, hlt0⟩
      have hneL : Bloose.Nonempty := ⟨w, hwL⟩
      have ht_le : t ≤ epsOf w := by
        calc t ≤ ε := hte
          _ ≤ epsOf w := by
            simp only [ε, hneL, ↓reduceDIte]
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem epsOf hwL)
      set s := (w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy
      have hs1 : s ≤ |s| + 1 := by linarith only [le_abs_self s]
      have hpos' : (0 : ℝ) < |s| + 1 := by positivity
      have h2 : t * (|s| + 1) ≤ (dualPlaneEval b₀.1 x₀ y₀ - dualPlaneEval w x₀ y₀) / 2 := by
        calc t * (|s| + 1)
            ≤ epsOf w * (|s| + 1) := by gcongr
          _ = (dualPlaneEval b₀.1 x₀ y₀ - dualPlaneEval w x₀ y₀) / 2 := by
              dsimp only [epsOf, s]; field_simp [hpos'.ne']
      have hts : t * s ≤ t * (|s| + 1) := by gcongr
      linarith only [hexp, hlt0, h2, hts]
    · have hwT : w ∈ Btight := Finset.mem_filter.mpr ⟨hwB, hwne, heq0⟩
      have hle := hdot_d_le w hwT
      have hne0 : (w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy ≠ 0 :=
        fun h0 ↦ hwNotRay (Finset.mem_filter.mpr ⟨hwT, h0⟩)
      have hlt_dot : (w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy < 0 := lt_of_le_of_ne hle hne0
      have hneg_t : t * ((w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy) < 0 :=
        mul_neg_of_pos_of_neg ht0 hlt_dot
      linarith only [hexp, heq0, hneg_t]
  -- Show `b₁ ∈ StrictFace B` by stepping `+ δ * n` from `(x₀ + (ε/2) dx, y₀ + (ε/2) dy)`.
  have hb₁_strict : IsStrictFace B b₁ := by
    refine ⟨hb₁B, ?_⟩
    set xm : ℝ := x₀ + (ε / 2) * dx
    set ym : ℝ := y₀ + (ε / 2) * dy
    have hb₁_m : dualPlaneEval b₁ xm ym = dualPlaneEval b₀.1 xm ym := by
      have hdot := (Finset.mem_filter.mp hb₁Ray).2
      have hident : dualPlaneEval b₁ xm ym - dualPlaneEval b₀.1 xm ym =
          (dualPlaneEval b₁ x₀ y₀ - dualPlaneEval b₀.1 x₀ y₀) +
          (ε / 2) * ((b₁ 0 - b₀.1 0) * dx + (b₁ 1 - b₀.1 1) * dy) := by
        simp only [xm, ym, dualPlaneEval_eq]; ring
      rw [hb₁_eq0, hdot] at hident; linarith only [hident]
    let delOf : Point3 → ℝ := fun w ↦
      (dualPlaneEval b₁ xm ym - dualPlaneEval w xm ym) /
        (2 * (|(w 0 - b₁ 0) * nx + (w 1 - b₁ 1) * ny| + 1))
    obtain ⟨δ, hδ_pos, hδ_le_all⟩ : ∃ δ : ℝ, 0 < δ ∧
        ∀ w ∈ B, w ≠ b₀.1 → w ∉ Bray → δ ≤ delOf w := by
      let Boff := B.filter (fun w ↦ w ≠ b₀.1 ∧ w ∉ Bray)
      let δ : ℝ := if h : Boff.Nonempty then (Boff.image delOf).min' (h.image _) else 1
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        split_ifs with h
        · have hmem := Finset.min'_mem (Boff.image delOf) (h.image _)
          rcases Finset.mem_image.mp hmem with ⟨w, hw, heq⟩
          rw [← heq]
          rcases Finset.mem_filter.mp hw with ⟨hwB, hwne0, hwNotRay⟩
          have hlt := hstrict_off_ray (ε / 2) (by linarith only [hε_pos])
            (by linarith only [hε_pos]) w hwB hwne0 hwNotRay
          rw [← hb₁_m] at hlt
          dsimp only [delOf]; positivity
        · norm_num
      refine ⟨δ, hδ_pos, fun w hwB hw0 hwR ↦ ?_⟩
      have hwO : w ∈ Boff := Finset.mem_filter.mpr ⟨hwB, hw0, hwR⟩
      have hneO : Boff.Nonempty := ⟨w, hwO⟩
      simp only [δ, hneO, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem delOf hwO)
    refine ⟨xm + δ * nx, ym + δ * ny, fun w hwB hwne ↦ ?_⟩
    have hn_sq : 0 < nx * nx + ny * ny := by
      dsimp only [nx, ny]
      rcases hd_ne with h | h
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr (neg_ne_zero.mpr h))
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
    by_cases hw0 : w = b₀.1
    · subst hw0
      have hexp : dualPlaneEval b₁ (xm + δ * nx) (ym + δ * ny) -
          dualPlaneEval b₀.1 (xm + δ * nx) (ym + δ * ny) =
          δ * (cVal b₁ * (nx * nx + ny * ny)) := by
        have h1 : dualPlaneEval b₁ (xm + δ * nx) (ym + δ * ny) -
            dualPlaneEval b₀.1 (xm + δ * nx) (ym + δ * ny) =
            (dualPlaneEval b₁ xm ym - dualPlaneEval b₀.1 xm ym) +
            δ * ((b₁ 0 - b₀.1 0) * nx + (b₁ 1 - b₀.1 1) * ny) := by
          simp only [dualPlaneEval_eq]; ring
        have hsub0 : dualPlaneEval b₁ xm ym - dualPlaneEval b₀.1 xm ym = 0 := sub_eq_zero.mpr hb₁_m
        rw [h1, hsub0, zero_add, hb₁_c.2.1, hb₁_c.2.2, mul_assoc, mul_assoc, ← mul_add]
      have hpos : 0 < δ * (cVal b₁ * (nx * nx + ny * ny)) :=
        mul_pos hδ_pos (mul_pos hb₁_c.1 hn_sq)
      exact sub_pos.mp (hexp.symm ▸ hpos)
    · by_cases hwR : w ∈ Bray
      · have hwc := hcVal_prop w hwR
        have hw_eq0 : dualPlaneEval w x₀ y₀ = dualPlaneEval b₀.1 x₀ y₀ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hwR).1).2.2
        have hw_dot : (w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy = 0 :=
          (Finset.mem_filter.mp hwR).2
        have hw_m : dualPlaneEval w xm ym = dualPlaneEval b₀.1 xm ym := by
          have h1 : dualPlaneEval w xm ym - dualPlaneEval b₀.1 xm ym =
              (dualPlaneEval w x₀ y₀ - dualPlaneEval b₀.1 x₀ y₀) +
              (ε / 2) * ((w 0 - b₀.1 0) * dx + (w 1 - b₀.1 1) * dy) := by
            simp only [xm, ym, dualPlaneEval_eq]; ring
          rw [hw_eq0, hw_dot] at h1; linarith only [h1]
        have hlt_c : cVal w < cVal b₁ := by
          refine lt_of_le_of_ne (hb₁_max w hwR) (fun heq ↦ hwne ?_)
          have hx_eq : w 0 = b₁ 0 := by
            calc w 0 = (w 0 - b₀.1 0) + b₀.1 0 := (sub_add_cancel _ _).symm
              _ = (b₁ 0 - b₀.1 0) + b₀.1 0 := by rw [hwc.2.1, hb₁_c.2.1, heq]
              _ = b₁ 0 := sub_add_cancel _ _
          have hy_eq : w 1 = b₁ 1 := by
            calc w 1 = (w 1 - b₀.1 1) + b₀.1 1 := (sub_add_cancel _ _).symm
              _ = (b₁ 1 - b₀.1 1) + b₀.1 1 := by rw [hwc.2.2, hb₁_c.2.2, heq]
              _ = b₁ 1 := sub_add_cancel _ _
          apply point3_ext hx_eq hy_eq
          have hde : dualPlaneEval w x₀ y₀ = dualPlaneEval b₁ x₀ y₀ := hw_eq0.trans hb₁_eq0.symm
          simp only [dualPlaneEval_eq, hx_eq, hy_eq] at hde
          linarith only [hde]
        have hexp : dualPlaneEval b₁ (xm + δ * nx) (ym + δ * ny) -
            dualPlaneEval w (xm + δ * nx) (ym + δ * ny) =
            δ * ((cVal b₁ - cVal w) * (nx * nx + ny * ny)) := by
          have h1 : dualPlaneEval b₁ (xm + δ * nx) (ym + δ * ny) -
              dualPlaneEval w (xm + δ * nx) (ym + δ * ny) =
              (dualPlaneEval b₁ xm ym - dualPlaneEval w xm ym) +
              δ * (((b₁ 0 - b₀.1 0) - (w 0 - b₀.1 0)) * nx +
                ((b₁ 1 - b₀.1 1) - (w 1 - b₀.1 1)) * ny) := by
            simp only [dualPlaneEval_eq]; ring
          have hsub0 : dualPlaneEval b₁ xm ym - dualPlaneEval w xm ym = 0 := by
            rw [hb₁_m, hw_m, sub_self]
          rw [h1, hsub0, zero_add, hb₁_c.2.1, hb₁_c.2.2, hwc.2.1, hwc.2.2,
            ← sub_mul, ← sub_mul, mul_assoc, mul_assoc, ← mul_add]
        have hpos : 0 < δ * ((cVal b₁ - cVal w) * (nx * nx + ny * ny)) :=
          mul_pos hδ_pos (mul_pos (sub_pos.mpr hlt_c) hn_sq)
        exact sub_pos.mp (hexp.symm ▸ hpos)
      · have hδ_le : δ ≤ delOf w := hδ_le_all w hwB hw0 hwR
        have hlt_m : dualPlaneEval w xm ym < dualPlaneEval b₁ xm ym := by
          rw [hb₁_m]
          exact hstrict_off_ray (ε / 2) (by linarith only [hε_pos])
            (by linarith only [hε_pos]) w hwB hw0 hwR
        set s := (w 0 - b₁ 0) * nx + (w 1 - b₁ 1) * ny
        have hs1 : s ≤ |s| + 1 := by linarith only [le_abs_self s]
        have hpos' : (0 : ℝ) < |s| + 1 := by positivity
        have h2 : δ * (|s| + 1) ≤ (dualPlaneEval b₁ xm ym - dualPlaneEval w xm ym) / 2 := by
          calc δ * (|s| + 1)
              ≤ delOf w * (|s| + 1) := by gcongr
            _ = (dualPlaneEval b₁ xm ym - dualPlaneEval w xm ym) / 2 := by
                dsimp only [delOf, s]; field_simp [hpos'.ne']
        have hexp : dualPlaneEval w (xm + δ * nx) (ym + δ * ny) -
            dualPlaneEval b₁ (xm + δ * nx) (ym + δ * ny) =
            (dualPlaneEval w xm ym - dualPlaneEval b₁ xm ym) + δ * s := by
          simp only [dualPlaneEval_eq, s]; ring
        have hds : δ * s ≤ δ * (|s| + 1) := by gcongr
        linarith only [hexp, hlt_m, h2, hds]
  let b₁SF : StrictFace B := ⟨b₁, hb₁_strict⟩
  have hline : ∀ t : ℝ, dualPlaneEval b₀.1 (x₀ + t * dx) (y₀ + t * dy) =
      dualPlaneEval b₁ (x₀ + t * dx) (y₀ + t * dy) := by
    intro t
    have hdot := (Finset.mem_filter.mp hb₁Ray).2
    have h1 : dualPlaneEval b₁ (x₀ + t * dx) (y₀ + t * dy) -
        dualPlaneEval b₀.1 (x₀ + t * dx) (y₀ + t * dy) =
        (dualPlaneEval b₁ x₀ y₀ - dualPlaneEval b₀.1 x₀ y₀) +
        t * ((b₁ 0 - b₀.1 0) * dx + (b₁ 1 - b₀.1 1) * dy) := by
      simp only [dualPlaneEval_eq]; ring
    rw [hb₁_eq0, hdot] at h1; linarith
  have hray_strict : ∀ t : ℝ, 0 < t → t < ε →
      ∀ w : StrictFace B, w ≠ b₀ → w ≠ b₁SF →
        dualPlaneEval w.1 (x₀ + t * dx) (y₀ + t * dy) <
          dualPlaneEval b₀.1 (x₀ + t * dx) (y₀ + t * dy) := by
    intro t ht0 hte w hwu hwv
    have hwne0 : w.1 ≠ b₀.1 := fun h ↦ hwu (Subtype.ext h)
    have hwne1 : w.1 ≠ b₁ := fun h ↦ hwv (Subtype.ext h)
    have hwNotRay : w.1 ∉ Bray := fun hR ↦ hBray_not_strict w.1 hR hwne1 w.2
    exact hstrict_off_ray t ht0 hte.le w.1 w.2.1 hwne0 hwNotRay
  refine ⟨b₁SF, ?_, hb₁_eq0.symm, dx, dy, hd_ne, hline, ε, hε_pos, hray_strict⟩
  refine ⟨fun h ↦ hb₁_ne (congr_arg Subtype.val h.symm),
    x₀ + (ε / 2) * dx, y₀ + (ε / 2) * dy, hline (ε / 2), ?_⟩
  exact hray_strict (ε / 2) (by linarith) (by linarith)

/-! ## 2D Polyhedron Extreme-Point / Parallel-Strip Dichotomy -/

/-- Any nonempty closed convex polyhedron in `ℝ²` defined by finitely many linear inequalities
`a * x + b * y ≤ c` either contains `(0, 0)`, contains an entire bounding line `a * x + b * y = c`,
or has a vertex where two non-parallel bounding lines meet. -/
public theorem polyhedron_2d_dichotomy {ι : Type*} (S : Finset ι) (a b c : ι → ℝ)
    (x₀ y₀ : ℝ) (h0 : ∀ i ∈ S, a i * x₀ + b i * y₀ ≤ c i) :
    (∀ i ∈ S, a i * 0 + b i * 0 ≤ c i) ∨
    (∃ i ∈ S, (a i ≠ 0 ∨ b i ≠ 0) ∧
      ∀ x y : ℝ, a i * x + b i * y = c i → ∀ k ∈ S, a k * x + b k * y ≤ c k) ∨
    (∃ i ∈ S, ∃ j ∈ S, a i * b j - b i * a j ≠ 0 ∧
      ∃ x y : ℝ, a i * x + b i * y = c i ∧ a j * x + b j * y = c j ∧
        ∀ k ∈ S, a k * x + b k * y ≤ c k) := by
  classical
  by_cases hall0 : ∀ i ∈ S, a i = 0 ∧ b i = 0
  · left
    intro i hi
    rcases hall0 i hi with ⟨ha, hb⟩
    have := h0 i hi
    rw [ha, hb] at this ⊢
    simpa using this
  · push Not at hall0
    rcases hall0 with ⟨i₁, hi₁S, hi₁_ne⟩
    have hi₁_nz : a i₁ ≠ 0 ∨ b i₁ ≠ 0 := by
      by_cases ha : a i₁ = 0
      · exact Or.inr (hi₁_ne ha)
      · exact Or.inl ha
    -- Step 1: move from `(x₀, y₀)` in direction `(a i₁, b i₁)` until hitting the first boundary.
    let S₁ := S.filter (fun k ↦ 0 < a k * a i₁ + b k * b i₁)
    have hS₁_ne : S₁.Nonempty := by
      refine ⟨i₁, Finset.mem_filter.mpr ⟨hi₁S, ?_⟩⟩
      rcases hi₁_nz with ha | hb
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hb)
    let tFn : ι → ℝ := fun k ↦ (c k - (a k * x₀ + b k * y₀)) / (a k * a i₁ + b k * b i₁)
    rcases S₁.exists_min_image tFn hS₁_ne with ⟨iStar, hiStar, hiStar_min⟩
    have hiStarS : iStar ∈ S := (Finset.mem_filter.mp hiStar).1
    have hiStar_pos : 0 < a iStar * a i₁ + b iStar * b i₁ := (Finset.mem_filter.mp hiStar).2
    have hiStar_nz : a iStar ≠ 0 ∨ b iStar ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hiStar_pos; norm_num at hiStar_pos
    let tStar := tFn iStar
    have htStar_nonneg : 0 ≤ tStar :=
      div_nonneg (sub_nonneg.mpr (h0 iStar hiStarS)) hiStar_pos.le
    let x₁ : ℝ := x₀ + tStar * a i₁
    let y₁ : ℝ := y₀ + tStar * b i₁
    have h1_feas : ∀ k ∈ S, a k * x₁ + b k * y₁ ≤ c k := by
      intro k hk
      have hexp : a k * x₁ + b k * y₁ =
        (a k * x₀ + b k * y₀) + tStar * (a k * a i₁ + b k * b i₁) := by
        dsimp only [x₁, y₁]; ring
      rw [hexp]
      by_cases hpos : 0 < a k * a i₁ + b k * b i₁
      · have hk1 : k ∈ S₁ := Finset.mem_filter.mpr ⟨hk, hpos⟩
        have hle := hiStar_min k hk1
        have hmul := mul_le_mul_of_nonneg_right hle hpos.le
        have hcancel : tFn k * (a k * a i₁ + b k * b i₁) = c k - (a k * x₀ + b k * y₀) := by
          dsimp only [tFn]; rw [div_mul_cancel₀ _ hpos.ne']
        linarith
      · push Not at hpos
        have := h0 k hk
        nlinarith
    have h1_tight : a iStar * x₁ + b iStar * y₁ = c iStar := by
      dsimp only [x₁, y₁, tStar, tFn]
      have hident : a iStar * (x₀ + (c iStar - (a iStar * x₀ + b iStar * y₀)) /
            (a iStar * a i₁ + b iStar * b i₁) * a i₁) +
          b iStar * (y₀ + (c iStar - (a iStar * x₀ + b iStar * y₀)) /
            (a iStar * a i₁ + b iStar * b i₁) * b i₁) =
          (a iStar * x₀ + b iStar * y₀) +
          ((c iStar - (a iStar * x₀ + b iStar * y₀)) / (a iStar * a i₁ + b iStar * b i₁)) *
            (a iStar * a i₁ + b iStar * b i₁) := by ring
      rw [hident, div_mul_cancel₀ _ hiStar_pos.ne']; ring
    -- Step 2: check if all constraints are parallel to `(a iStar, b iStar)`.
    by_cases hpar : ∀ k ∈ S, a iStar * b k - b iStar * a k = 0
    · right; left
      refine ⟨iStar, hiStarS, hiStar_nz, fun x y hxy k hk ↦ ?_⟩
      have hdet := hpar k hk
      have hnorm : 0 < a iStar * a iStar + b iStar * b iStar := by
        rcases hiStar_nz with ha | hb
        · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg _)
        · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hb)
      have hsame : (a iStar * a iStar + b iStar * b iStar) *
          ((a k * x + b k * y) - (a k * x₁ + b k * y₁)) =
          (a k * a iStar + b k * b iStar) *
          ((a iStar * x + b iStar * y) - (a iStar * x₁ + b iStar * y₁)) := by
        linear_combination (a iStar * (y - y₁) - b iStar * (x - x₁)) * hdet
      rw [hxy, h1_tight, sub_self, mul_zero] at hsame
      have hdiff0 : (a k * x + b k * y) - (a k * x₁ + b k * y₁) = 0 :=
        (mul_eq_zero.mp hsame).resolve_left hnorm.ne'
      linarith [h1_feas k hk]
    · right; right
      push Not at hpar
      rcases hpar with ⟨j₀, hj₀S, hj₀_ne⟩
      let sgn : ℝ := if 0 < a iStar * b j₀ - b iStar * a j₀ then 1 else -1
      have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hj₀_pos : 0 < sgn * (a iStar * b j₀ - b iStar * a j₀) := by
        dsimp only [sgn]
        split_ifs with h
        · linarith
        · have hlt : a iStar * b j₀ - b iStar * a j₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hj₀_ne
          linarith
      let S₂ := S.filter (fun k ↦ 0 < sgn * (a iStar * b k - b iStar * a k))
      have hS₂_ne : S₂.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀S, hj₀_pos⟩⟩
      let sFn : ι → ℝ := fun k ↦
        (c k - (a k * x₁ + b k * y₁)) / (sgn * (a iStar * b k - b iStar * a k))
      rcases S₂.exists_min_image sFn hS₂_ne with ⟨jStar, hjStar, hjStar_min⟩
      have hjStarS : jStar ∈ S := (Finset.mem_filter.mp hjStar).1
      have hjStar_pos : 0 < sgn * (a iStar * b jStar - b iStar * a jStar) :=
        (Finset.mem_filter.mp hjStar).2
      have hjStar_det : a iStar * b jStar - b iStar * a jStar ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hjStar_pos; exact lt_irrefl 0 hjStar_pos
      let sStar := sFn jStar
      have hsStar_nonneg : 0 ≤ sStar :=
        div_nonneg (sub_nonneg.mpr (h1_feas jStar hjStarS)) hjStar_pos.le
      let x₂ : ℝ := x₁ + sStar * (sgn * (-b iStar))
      let y₂ : ℝ := y₁ + sStar * (sgn * a iStar)
      refine ⟨iStar, hiStarS, jStar, hjStarS, hjStar_det, x₂, y₂, ?_, ?_, ?_⟩
      · have h1 : a iStar * x₂ + b iStar * y₂ = a iStar * x₁ + b iStar * y₁ := by
          dsimp only [x₂, y₂]; ring
        rw [h1, h1_tight]
      · have h1 : a jStar * x₂ + b jStar * y₂ = (a jStar * x₁ + b jStar * y₁) +
            sStar * (sgn * (a iStar * b jStar - b iStar * a jStar)) := by
          dsimp only [x₂, y₂]; ring
        rw [h1]; dsimp only [sStar, sFn]; rw [div_mul_cancel₀ _ hjStar_pos.ne']; ring
      · intro k hk
        have h1 : a k * x₂ + b k * y₂ = (a k * x₁ + b k * y₁) +
            sStar * (sgn * (a iStar * b k - b iStar * a k)) := by
          dsimp only [x₂, y₂]; ring
        rw [h1]
        by_cases hpos : 0 < sgn * (a iStar * b k - b iStar * a k)
        · have hk2 : k ∈ S₂ := Finset.mem_filter.mpr ⟨hk, hpos⟩
          have hle := hjStar_min k hk2
          have hmul := mul_le_mul_of_nonneg_right hle hpos.le
          have hcancel : sFn k * (sgn * (a iStar * b k - b iStar * a k)) =
              c k - (a k * x₁ + b k * y₁) := by
            dsimp only [sFn]; rw [div_mul_cancel₀ _ hpos.ne']
          linarith
        · push Not at hpos
          have := h1_feas k hk
          nlinarith

end Papers.arxiv_2607_19754
