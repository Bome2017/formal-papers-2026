module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22538.Defs
public import Papers.arxiv_2606_22538.QutritBridgeDiscrete

import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2606_22538.NodeEdgeBounds
import Papers.arxiv_2606_22538.QutritBridgeBucketsR2
import Papers.arxiv_2606_22538.QutritBridgeBucketsR3
import Papers.arxiv_2606_22538.TwoCenterJacobi

/-!
# Qutrit Bridge Bulk Two-Center Ratio Bounds (`arXiv:2606.22538`)

This module proves the continuous separation-ratio regimes (`R1`, `R2`, `R3a`, `R3b`, `R4`) and
assembles them with the endpoint bounds and discrete points in `QutritBridgeDiscrete` and the 20
bucket certificates in `QutritBridgeBucketsR2`/`R3` to prove `qutrit_bridge_bulk_ratio`.

## Main results

* `Papers.arxiv_2606_22538.qutrit_bridge_bulk_step`
* `Papers.arxiv_2606_22538.qutrit_bridge_bulk_ratio`
-/

public section

namespace Papers.arxiv_2606_22538

/-! ### 1. Continuous Regimes (`R1`, `R2`, `R3a`, `R3b`, `R4`) -/

section ContinuousRegimes

private lemma bridge_le_of_sq_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (y - x)]

private lemma bridge_u_of_v {a b : ℝ} (hb : b ≠ 0) (hab : b + 8 * a ≠ 0) :
    (1 - a / b) / (1 + 8 * (a / b)) = (b - a) / (b + 8 * a) := by
  have hden : 1 + 8 * (a / b) ≠ 0 := by
    intro h
    have h1 : b * (1 + 8 * (a / b)) = b + 8 * a := by field_simp [hb]
    rw [h, mul_zero] at h1
    exact hab h1.symm
  rw [div_eq_div_iff hden hab]
  field_simp [hb]

private lemma bridge_quad_div {x y z d1 d2 : ℝ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
    x / d1 * (y / d2) ^ 2 - z * (y / d2) + d1 =
      (x * y ^ 2 - z * d1 * y * d2 + d1 ^ 2 * d2 ^ 2) / (d1 * d2 ^ 2) := by
  field_simp [h1, h2]

private lemma bridge_R1_even_core {t r : ℝ} (hr : 0 ≤ r) (hR1 : 10 * r ≤ 3 * t)
    (hDv_pos : 0 < 64 * t - 22 * r) (hDth_pos : 0 < 8 * (110 * t - 17 * r)) :
    let v := (47 * t - 21 * r) / (64 * t - 22 * r)
    let θb := 17 * (2 * t - r) / (8 * (110 * t - 17 * r))
    (1 - v ^ 2) * ((1 + θb + (58 / 25 : ℝ) * Real.sqrt θb) * (1 + 8 * θb)) ≤ (1 - θb) ^ 2 := by
  dsimp only
  set a : ℝ := r
  set b : ℝ := 3 * t - 10 * r
  have ha : 0 ≤ a := hr
  have hb : 0 ≤ b := by dsimp [b]; linarith
  set Nv := 47 * t - 21 * r
  set Dv := 64 * t - 22 * r
  set Nth := 17 * (2 * t - r)
  set Dth := 8 * (110 * t - 17 * r)
  set v := Nv / Dv
  set θb := Nth / Dth
  set D0 := (Dth - Nth) ^ 2 * Dv ^ 2 - (Dv ^ 2 - Nv ^ 2) * (Dth + Nth) * (Dth + 8 * Nth)
  have hD0_nn : 0 ≤ D0 := by
    have hcert : (9 / 4 : ℝ) * D0 =
        26241600 * b ^ 4 + 953672840 * a * b ^ 3 + 12987691496 * a ^ 2 * b ^ 2 +
        78555362932 * a ^ 3 * b + 178052714701 * a ^ 4 := by
      have hteq : t = (10 * a + b) / 3 := by dsimp [a, b]; ring
      have hreq : r = a := rfl
      dsimp [D0, Dth, Nth, Dv, Nv]; rw [hteq, hreq]; ring
    have : 0 ≤ (9 / 4 : ℝ) * D0 := by rw [hcert]; positivity
    linarith
  have hsq : (58 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth)) ^ 2 * (Nth * Dth) ≤ (25 * D0) ^ 2 := by
    have hcert : (81 / 16 : ℝ) * ((25 * D0) ^ 2 -
        (58 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth)) ^ 2 * (Nth * Dth)) =
        63392479473438720 * b ^ 8 + 4145799761075708928 * a * b ^ 7 +
        116893370285415907392 * a ^ 2 * b ^ 6 + 1848206012010834643072 * a ^ 3 * b ^ 5 +
        17809833390598955517440 * a ^ 4 * b ^ 4 + 106014473488975423298320 * a ^ 5 * b ^ 3 +
        373782306310510793747488 * a ^ 6 * b ^ 2 + 687158446127436654921032 * a ^ 7 * b +
        455474068057210885350937 * a ^ 8 := by
      have hteq : t = (10 * a + b) / 3 := by dsimp [a, b]; ring
      have hreq : r = a := rfl
      dsimp [D0, Dth, Nth, Dv, Nv]; rw [hteq, hreq]; ring
    have : 0 ≤ (81 / 16 : ℝ) * ((25 * D0) ^ 2 -
        (58 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth)) ^ 2 * (Nth * Dth)) := by rw [hcert]; positivity
    linarith
  have hNth_nn : 0 ≤ Nth := by dsimp [Nth]; linarith
  have hrad : 58 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth) ≤ 25 * D0 := by
    have hsq' : (58 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth)) ^ 2 ≤
        (25 * D0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hNth_nn hDth_pos.le)]; exact hsq
    exact bridge_le_of_sq_le_sq (by linarith) hsq'
  have hsqrt_eq : Real.sqrt θb = Real.sqrt (Nth * Dth) / Dth := by
    dsimp [θb]; rw [eq_div_iff hDth_pos.ne', Real.sqrt_div hNth_nn, Real.sqrt_mul hNth_nn,
      div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hDth_pos).ne', mul_assoc,
      Real.mul_self_sqrt hDth_pos.le]
  have hdiff : (1 - v ^ 2) * ((1 + θb + (58 / 25 : ℝ) * Real.sqrt θb) * (1 + 8 * θb)) -
      (1 - θb) ^ 2 =
      (58 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth) - 25 * D0) /
        (25 * Dv ^ 2 * Dth ^ 2) := by
    rw [hsqrt_eq]
    have hgen : ∀ (nv dv nth dth s : ℝ), dv ≠ 0 → dth ≠ 0 →
        (1 - (nv / dv) ^ 2) * ((1 + nth / dth + (58 / 25 : ℝ) * (s / dth)) *
          (1 + 8 * (nth / dth))) - (1 - nth / dth) ^ 2 =
        (58 * (dv ^ 2 - nv ^ 2) * (dth + 8 * nth) * s -
          25 * ((dth - nth) ^ 2 * dv ^ 2 -
            (dv ^ 2 - nv ^ 2) * (dth + nth) * (dth + 8 * nth))) /
          (25 * dv ^ 2 * dth ^ 2) := by
      intro nv dv nth dth s hdv hdth; field_simp [hdv, hdth]; ring
    dsimp only [v, θb, D0]
    exact hgen Nv Dv Nth Dth (Real.sqrt (Nth * Dth)) hDv_pos.ne' hDth_pos.ne'
  have hnum : 58 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth) * Real.sqrt (Nth * Dth) - 25 * D0 ≤ 0 := by
    linarith
  linarith [div_nonpos_of_nonpos_of_nonneg hnum (show 0 ≤ 25 * Dv ^ 2 * Dth ^ 2 by positivity)]

private lemma bridge_R1_odd_core {t r : ℝ} (hr3 : 3 ≤ r) (hR1 : 10 * r ≤ 3 * t)
    (hDv_pos : 0 < 64 * t - 22 * r) (hDth_pos : 0 < 8 * (110 * t - 17 * r)) :
    let v := (47 * t - 21 * r) / (64 * t - 22 * r)
    let θodd := 17 * (2 * t - 1 - r) / (8 * (110 * t - 17 * r))
    let S1 := 7 * (r + 1)
    (1 - v ^ 2) * ((1 + θodd + 4 / S1 + (75 / 58 : ℝ) * Real.sqrt θodd) * (1 + 8 * θodd)) ≤
      (1 - θodd) ^ 2 := by
  dsimp only
  set a : ℝ := r - 3
  set b : ℝ := 3 * t - 10 * r
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  set Nv := 47 * t - 21 * r
  set Dv := 64 * t - 22 * r
  set Nth3 := 17 * (2 * t - 1 - r)
  set Dth := 8 * (110 * t - 17 * r)
  set S1 := 7 * (r + 1)
  have hS1_p : 0 < S1 := by dsimp [S1]; linarith
  set v := Nv / Dv
  set θodd := Nth3 / Dth
  set D0 := S1 * (Dth - Nth3) ^ 2 * Dv ^ 2 -
    (Dv ^ 2 - Nv ^ 2) * (S1 * (Dth + Nth3) + 4 * Dth) * (Dth + 8 * Nth3)
  have hD0_nn : 0 ≤ D0 := by
    have hcert : (9 / 4 : ℝ) * D0 =
        292824232986240 + 42822169902096 * b + 2347683265744 * b ^ 2 + 57186939984 * b ^ 3 +
        522213120 * b ^ 4 + 489186213327960 * a + 57432634476836 * a * b +
        2374886731916 * a * b ^ 2 + 38988646228 * a * b ^ 3 + 183691200 * a * b ^ 4 +
        327621524870734 * a ^ 2 + 28963319109448 * a ^ 2 * b + 803516117722 * a ^ 2 * b ^ 2 +
        6675709880 * a ^ 2 * b ^ 3 + 109950967680479 * a ^ 3 + 6508704786632 * a ^ 3 * b +
        90913840472 * a ^ 3 * b ^ 2 + 18489931830128 * a ^ 4 + 549887540524 * a ^ 4 * b +
        1246369002907 * a ^ 5 := by
      have hreq : r = a + 3 := by dsimp [a]; ring
      have hteq : t = (10 * (a + 3) + b) / 3 := by dsimp [a, b]; ring
      dsimp [D0, S1, Dth, Nth3, Dv, Nv]; rw [hteq, hreq]; ring
    have : 0 ≤ (9 / 4 : ℝ) * D0 := by rw [hcert]; positivity
    linarith
  have hsq : (75 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth3)) ^ 2 * (Nth3 * Dth) ≤
      (58 * D0) ^ 2 := by
    have hcert : (81 / 64 : ℝ) * ((58 * D0) ^ 2 -
        (75 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth3)) ^ 2 * (Nth3 * Dth)) =
        33923738345397628763572958361600 + 9917582691737353158823047425280 * b +
        1269025300471115913766932600576 * b ^ 2 + 92826728562957661250558220288 * b ^ 3 +
        4245452684071150673637677824 * b ^ 4 + 124312470990238193786810112 * b ^ 5 +
        2275812959259406515008256 * b ^ 6 + 23815669408726165954560 * b ^ 7 +
        109068826565232230400 * b ^ 8 + 118885028715824732458764692572800 * a +
        31579650215960030034619498185600 * a * b +
        3633788063332394191031298337152 * a * b ^ 2 +
        235982529536516563111931944960 * a * b ^ 3 +
        9426605714428244662573549312 * a * b ^ 4 +
        235956378353130540947526272 * a * b ^ 5 + 3584966458788511759903104 * a * b ^ 6 +
        29813934429567929733120 * a * b ^ 7 + 101208767829700608000 * a * b ^ 8 +
        187313246982688313505867760494720 * a ^ 2 +
        44602411554753626069850125341008 * a ^ 2 * b +
        4535909083618587636107893864944 * a ^ 2 * b ^ 2 +
        255562691052623835196935549952 * a ^ 2 * b ^ 3 +
        8635943981482581581944138672 * a ^ 2 * b ^ 4 +
        176271946668581831314971632 * a ^ 2 * b ^ 5 +
        2059772435281394306338864 * a ^ 2 * b ^ 6 +
        11812210052758782374400 * a ^ 2 * b ^ 7 + 20860070310858240000 * a ^ 2 * b ^ 8 +
        174728982517205899539794085856200 * a ^ 3 +
        36678077126144548756865122380976 * a ^ 3 * b +
        3224927975070613036307442402240 * a ^ 3 * b ^ 2 +
        152959306775123983608133530176 * a ^ 3 * b ^ 3 +
        4185211696074355970946620184 * a ^ 3 * b ^ 4 +
        65006769356172772319350288 * a ^ 3 * b ^ 5 +
        515327974990584909885760 * a ^ 3 * b ^ 6 +
        1506734623653555072000 * a ^ 3 * b ^ 7 +
        106863139249733865758484977252716 * a ^ 4 +
        19355130074802671093065226390008 * a ^ 4 * b +
        1428816701023492255173711741104 * a ^ 4 * b ^ 2 +
        54679124690122626460766519800 * a ^ 4 * b ^ 3 +
        1133066111891624329186843292 * a ^ 4 * b ^ 4 +
        11863563327552397159402592 * a ^ 4 * b ^ 5 +
        47593309446772714475200 * a ^ 4 * b ^ 6 +
        44774774900128722839705245295572 * a ^ 5 +
        6797757046061205265992761273200 * a ^ 5 * b +
        404063223892293915804154839644 * a ^ 5 * b ^ 2 +
        11680696620423669745061870352 * a ^ 5 * b ^ 3 +
        162642702325527076185569792 * a ^ 5 * b ^ 4 +
        858669606083744589653120 * a ^ 5 * b ^ 5 +
        13016098761262975163492895246185 * a ^ 6 +
        1589123164238289097939702975080 * a ^ 6 * b +
        71242716155687995383074893960 * a ^ 6 * b ^ 2 +
        1381308263224929911523286376 * a ^ 6 * b ^ 3 +
        9678197560748282416085984 * a ^ 6 * b ^ 4 +
        2592288948639286428385547439100 * a ^ 7 +
        238461295904828457357297133496 * a ^ 7 * b +
        7161805223494259291438802716 * a ^ 7 * b ^ 2 +
        69783091690274271623276816 * a ^ 7 * b ^ 3 +
        338513999775754053073392219890 * a ^ 8 +
        20844298737743353109783109872 * a ^ 8 * b +
        314334862532430303629157344 * a ^ 8 * b ^ 2 +
        26173284952524238356402165472 * a ^ 9 + 808728552612285528690816776 * a ^ 9 * b +
        909905727963222481208015809 * a ^ 10 := by
      have hreq : r = a + 3 := by dsimp [a]; ring
      have hteq : t = (10 * (a + 3) + b) / 3 := by dsimp [a, b]; ring
      dsimp [D0, S1, Dth, Nth3, Dv, Nv]; rw [hteq, hreq]; ring
    have : 0 ≤ (81 / 64 : ℝ) * ((58 * D0) ^ 2 -
        (75 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth3)) ^ 2 * (Nth3 * Dth)) := by
      rw [hcert]; positivity
    linarith
  have hNth3_nn : 0 ≤ Nth3 := by dsimp [Nth3]; linarith
  have hrad : 75 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth3) * Real.sqrt (Nth3 * Dth) ≤
      58 * D0 := by
    have hsq' : (75 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth3) *
        Real.sqrt (Nth3 * Dth)) ^ 2 ≤ (58 * D0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hNth3_nn hDth_pos.le)]; exact hsq
    exact bridge_le_of_sq_le_sq (by linarith) hsq'
  have hsqrt_eq : Real.sqrt θodd = Real.sqrt (Nth3 * Dth) / Dth := by
    dsimp [θodd]; rw [eq_div_iff hDth_pos.ne', Real.sqrt_div hNth3_nn, Real.sqrt_mul hNth3_nn,
      div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hDth_pos).ne', mul_assoc,
      Real.mul_self_sqrt hDth_pos.le]
  have hdiff : (1 - v ^ 2) * ((1 + θodd + 4 / S1 + (75 / 58 : ℝ) * Real.sqrt θodd) *
        (1 + 8 * θodd)) - (1 - θodd) ^ 2 =
      (75 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth3) * Real.sqrt (Nth3 * Dth) - 58 * D0) /
        (58 * S1 * Dv ^ 2 * Dth ^ 2) := by
    rw [hsqrt_eq]
    have hgen : ∀ (nv dv nth dth s1 s : ℝ), s1 ≠ 0 → dv ≠ 0 → dth ≠ 0 →
        (1 - (nv / dv) ^ 2) * ((1 + nth / dth + 4 / s1 + (75 / 58 : ℝ) * (s / dth)) *
          (1 + 8 * (nth / dth))) - (1 - nth / dth) ^ 2 =
        (75 * s1 * (dv ^ 2 - nv ^ 2) * (dth + 8 * nth) * s -
          58 * (s1 * (dth - nth) ^ 2 * dv ^ 2 -
            (dv ^ 2 - nv ^ 2) * (s1 * (dth + nth) + 4 * dth) * (dth + 8 * nth))) /
          (58 * s1 * dv ^ 2 * dth ^ 2) := by
      intro nv dv nth dth s1 s hs1 hdv hdth; field_simp [hs1, hdv, hdth]; ring
    dsimp only [v, θodd, D0]
    exact hgen Nv Dv Nth3 Dth S1 (Real.sqrt (Nth3 * Dth)) hS1_p.ne' hDv_pos.ne' hDth_pos.ne'
  have hnum : 75 * S1 * (Dv ^ 2 - Nv ^ 2) * (Dth + 8 * Nth3) *
      Real.sqrt (Nth3 * Dth) - 58 * D0 ≤ 0 := by linarith
  linarith [div_nonpos_of_nonpos_of_nonneg hnum (show 0 ≤ 58 * S1 * Dv ^ 2 * Dth ^ 2 by positivity)]

private lemma bridge_riccati_of_num_nonpos {n t r : ℕ} {Nv Dv Nu Du : ℝ}
    (ht : 2 ≤ t) (hr1 : 1 ≤ r) (hrt : r < 2 * t) (hbridge : 72 * t < 17 * n)
    (hNv : 0 < Nv) (hDv : 0 < Dv) (hlt : Nv < Dv)
    (hNu : Nu = Dv - Nv) (hDu : Du = Dv + 8 * Nv)
    (hnum : 8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) * Nu ^ 2 -
      (8 * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) * Nu * Du +
      (t : ℝ) ^ 2 * Du ^ 2 ≤ 0) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      Nv / Dv ≤ lloydSum 9 n t (r + 1) / lloydSum 9 n t r := by
  set v : ℝ := Nv / Dv
  set u : ℝ := (1 - v) / (1 + 8 * v)
  have hv_pos : 0 < v := div_pos hNv hDv
  have hv_lt1 : v < 1 := (div_lt_one hDv).mpr hlt
  have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
  have hu_lt1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDu_pos : 0 < Du := by linarith
  have hU_eq : u = Nu / Du := by
    dsimp [u, v]
    rw [bridge_u_of_v hDv.ne' (by linarith), hNu, hDu]
  have hcast1 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hcast2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
  have hquad : riccatiA 9 (n - 2) t * u ^ 2 - riccatiB 9 (n - 2) (r - 1) t * u + (t : ℝ) ≤ 0 := by
    rw [riccatiA_eq, riccatiB_eq]; simp only [Nat.cast_ofNat]; rw [hU_eq, hcast1, hcast2]
    have hdiv : ((9 : ℝ) - 1) * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) / (t : ℝ) *
          (Nu / Du) ^ 2 -
        (((9 : ℝ) - 1) * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - ((9 : ℝ) - 2) * ((t : ℝ) - 1)) *
          (Nu / Du) + (t : ℝ) =
        (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) * Nu ^ 2 -
          (8 * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) * Nu * Du +
          (t : ℝ) ^ 2 * Du ^ 2) / ((t : ℝ) * Du ^ 2) := by
      simpa only [show (9 : ℝ) - 1 = 8 by norm_num, show (9 : ℝ) - 2 = 7 by norm_num] using
        bridge_quad_div (x := 8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1)) (y := Nu)
          (z := 8 * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - 7 * ((t : ℝ) - 1))
          ht_pos.ne' hDu_pos.ne'
    rw [hdiv]; exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have hL := lloydSum_succ_s_ratio_of_riccati (Q := 9) (n := n) (t := t) (s := r) (u := u)
    (by omega) (by omega) hr1 (by omega) (by omega) hu_pos hu_lt1 hquad
  simp only [Nat.cast_ofNat] at hL
  have hv_eq : (1 - u) / (1 + ((9 : ℝ) - 1) * u) = v := by
    have hden : 0 < 1 + 8 * v := by linarith
    dsimp [u]; field_simp [hden.ne']; ring
  exact ⟨hL.1, hL.2.1, by have hLr := hL.2.2; rwa [hv_eq] at hLr⟩

private lemma bridge_e_nonneg {n t : ℕ} (hbridge : 72 * t < 17 * n) :
    0 ≤ 17 * (n : ℝ) - 72 * (t : ℝ) - 1 := by
  have hR : 72 * (t : ℝ) + 1 ≤ 17 * (n : ℝ) := by
    exact_mod_cast (show 72 * t + 1 ≤ 17 * n by omega)
  linarith

/-- Riccati lower bound on `L(r + 1) / L(r)` in Regime `R1` (`10 * r ≤ 3 * t`, `2 ≤ r`). -/
private lemma bridge_riccati_R1 {n t r : ℕ} (ht : 2 ≤ t) (hr2 : 2 ≤ r) (hR1 : 10 * r ≤ 3 * t)
    (hbridge : 72 * t < 17 * n) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      (47 * (t : ℝ) - 21 * (r : ℝ)) / (64 * (t : ℝ) - 22 * (r : ℝ)) ≤
        lloydSum 9 n t (r + 1) / lloydSum 9 n t r := by
  have hR1_R : 10 * (r : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hR1
  have hr2_R : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
  refine bridge_riccati_of_num_nonpos ht (by omega) (by omega) hbridge
    (by linarith) (by linarith) (by linarith)
    (Nu := 17 * (t : ℝ) - (r : ℝ)) (Du := 440 * (t : ℝ) - 190 * (r : ℝ))
    (by ring) (by ring) ?_
  have he := bridge_e_nonneg hbridge
  set e : ℝ := 17 * (n : ℝ) - 72 * (t : ℝ) - 1
  set a : ℝ := (r : ℝ) - 2
  set b : ℝ := 3 * (t : ℝ) - 10 * (r : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hcert : -(459 / 2 : ℝ) * (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
        (17 * (t : ℝ) - (r : ℝ)) ^ 2 -
      (8 * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
        (17 * (t : ℝ) - (r : ℝ)) * (440 * (t : ℝ) - 190 * (r : ℝ)) +
      (t : ℝ) ^ 2 * (440 * (t : ℝ) - 190 * (r : ℝ)) ^ 2) =
      1034925392 + 155735928 * b + 7760964 * b ^ 2 + 128074 * b ^ 3 + 1725213552 * a +
      180686532 * a * b + 5053248 * a * b ^ 2 + 17865 * a * b ^ 3 + 1035766908 * a ^ 2 +
      63918654 * a ^ 2 * b + 587250 * a ^ 2 * b ^ 2 + 259319440 * a ^ 3 +
      6254685 * a ^ 3 * b + 21686850 * a ^ 4 + 197089392 * e + 31189728 * e * b +
      1642044 * e * b ^ 2 + 28764 * e * b ^ 3 + 294964752 * e * a + 31121592 * e * a * b +
      819288 * e * a * b ^ 2 + 147147708 * e * a ^ 2 + 7763364 * e * a ^ 2 * b +
      24468840 * e * a ^ 3 := by
    have hreq : (r : ℝ) = a + 2 := by dsimp [a]; ring
    have hteq : (t : ℝ) = (10 * (a + 2) + b) / 3 := by dsimp [a, b]; ring
    have hneq : (n : ℝ) = (72 * ((10 * (a + 2) + b) / 3) + e + 1) / 17 := by
      dsimp [e]; rw [← hteq]; ring
    rw [hneq, hreq, hteq]; ring
  have hnn : 0 ≤ -(459 / 2 : ℝ) * (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
        (17 * (t : ℝ) - (r : ℝ)) ^ 2 -
      (8 * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
        (17 * (t : ℝ) - (r : ℝ)) * (440 * (t : ℝ) - 190 * (r : ℝ)) +
      (t : ℝ) ^ 2 * (440 * (t : ℝ) - 190 * (r : ℝ)) ^ 2) := by rw [hcert]; positivity
  linarith

private lemma bridge_theta_max_le {n t r : ℕ} (ht : 2 ≤ t) (hrt : r < 2 * t)
    (hbridge : 72 * t < 17 * n) :
    let kmax := t - (r + 1) / 2
    (kmax : ℝ) / (((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1)) ≤
      17 * (2 * (t : ℝ) - (r : ℝ)) / (8 * (110 * (t : ℝ) - 17 * (r : ℝ))) := by
  intro kmax
  have hbridge_R : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
  have hrt_R : (r : ℝ) < 2 * (t : ℝ) := by exact_mod_cast hrt
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden1 : (0 : ℝ) < ((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) :=
    mul_pos (Nat.cast_pos.mpr (by dsimp [kmax]; omega)) (by norm_num)
  have hden2 : 0 < 8 * (110 * (t : ℝ) - 17 * (r : ℝ)) := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hk_le : 2 * (kmax : ℝ) ≤ 2 * (t : ℝ) - (r : ℝ) := by
    have : 2 * kmax ≤ 2 * t - r := by dsimp [kmax]; omega
    have hR : ((2 * kmax : ℕ) : ℝ) ≤ ((2 * t - r : ℕ) : ℝ) := Nat.cast_le.mpr this
    push_cast [Nat.cast_sub (show r ≤ 2 * t by omega)] at hR; linarith
  have hsub : ((n - 1 - r - kmax + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - (kmax : ℝ) := by
    have : n - 1 - r - kmax + 1 = n - r - kmax := by dsimp [kmax]; omega
    rw [this, Nat.cast_sub (by dsimp [kmax]; omega), Nat.cast_sub (by omega)]
  rw [hsub]; nlinarith [Nat.cast_nonneg (α := ℝ) kmax]

/-- **Regime `R1` (`10 * r ≤ 3 * t`, `2 ≤ r`)**: Option A (`λ = 29/25`) with
`v₁(t, r) = (47 * t - 21 * r) / (64 * t - 22 * r)`. -/
private lemma bridge_step_R1 {n t r : ℕ} (ht : 2 ≤ t) (hr2 : 2 ≤ r) (hR1 : 10 * r ≤ 3 * t)
    (hbridge : 72 * t < 17 * n) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  have hL := bridge_riccati_R1 ht hr2 hR1 hbridge
  have hbridge_R : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
  have hR1_R : 10 * (r : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hR1
  have hr2_R : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
  set v : ℝ := (47 * (t : ℝ) - 21 * (r : ℝ)) / (64 * (t : ℝ) - 22 * (r : ℝ))
  have hDv_pos : 0 < 64 * (t : ℝ) - 22 * (r : ℝ) := by linarith
  have hv_pos : 0 < v := div_pos (by linarith) hDv_pos
  have hv_lt1 : v < 1 := (div_lt_one hDv_pos).mpr (by linarith)
  have hL_ratio : v ≤ lloydSum 9 n t (r + 1) / lloydSum 9 n t r := hL.2.2
  -- Option A (`lam = 29/25`) upper bound on `c(r+1) / c(r)`
  set kmax : ℕ := t - (r + 1) / 2
  set θmax : ℝ := (kmax : ℝ) / (((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1))
  set Nth : ℝ := 17 * (2 * (t : ℝ) - (r : ℝ))
  set Dth : ℝ := 8 * (110 * (t : ℝ) - 17 * (r : ℝ))
  set θb : ℝ := Nth / Dth
  have hDth_pos : 0 < Dth := by dsimp [Dth]; linarith
  have hθ_le : θmax ≤ θb := bridge_theta_max_le ht (by omega) hbridge
  have hθb_lt : θb < 1 := by dsimp [θb, Nth, Dth]; rw [div_lt_one hDth_pos]; linarith
  have hopt := twoBallInter_ratio_optA (Q := 9) (n := n) (t := t) (s := r) (lam := 29 / 25)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_ofNat] using hθ_le.trans_lt hθb_lt)
  simp only [Nat.cast_ofNat] at hopt
  refine ⟨hL.1, hL.2.1, qutrit_bridge_step_of_v hv_pos hL.1 hL.2.1
    hL_ratio hopt.1 (hopt.2.trans ?_)⟩
  set β : ℝ := if r % 2 = 0 then (29 / 25 : ℝ) * Real.sqrt θmax
    else max ((29 / 25 : ℝ) * Real.sqrt θmax)
      (3 / (4 * (29 / 25 : ℝ)) * Real.sqrt θmax + 2 / (((r + 1 : ℕ) : ℝ) * ((9 : ℝ) - 2)))
  set γ : ℝ := 2 * (θmax + β) / (1 - θmax)
  set δ : ℝ := (9 : ℝ) * θmax / (1 - θmax)
  have hθ_nn : 0 ≤ θmax := by dsimp [θmax]; positivity
  have h1mθ : 0 < 1 - θmax := by linarith [hθ_le.trans_lt hθb_lt]
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith
  have hβ_nn : 0 ≤ β := by
    dsimp [β]; split_ifs
    · positivity
    · exact le_trans (by positivity) (le_max_left _ _)
  suffices hprod : (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤ 1 by
    have hgd : 0 < (1 + γ) * (1 + δ) :=
      mul_pos (by linarith [div_nonneg (by linarith : 0 ≤ 2 * (θmax + β)) h1mθ.le])
        (by linarith [div_nonneg (by linarith : 0 ≤ 9 * θmax) h1mθ.le])
    have h1 : 1 - v ^ 2 ≤ 1 / ((1 + γ) * (1 + δ)) := by rw [le_div_iff₀ hgd]; linarith
    linarith
  by_cases hbr : β ≤ (29 / 25 : ℝ) * Real.sqrt θmax
  · -- Main branch
    have hθb_nn : 0 ≤ θb := div_nonneg (by dsimp [Nth]; linarith) hDth_pos.le
    have h1mθb : 0 < 1 - θb := by linarith
    have h1pδ : 1 + δ ≤ (1 + 8 * θb) / (1 - θb) := by
      have h1 : δ ≤ 9 * θb / (1 - θb) := div_le_div₀ (by linarith) (by linarith) h1mθb (by linarith)
      have heq : 1 + 9 * θb / (1 - θb) = (1 + 8 * θb) / (1 - θb) := by field_simp [h1mθb.ne']; ring
      linarith
    have h1pγ : 1 + γ ≤ (1 + θb + (58 / 25 : ℝ) * Real.sqrt θb) / (1 - θb) := by
      have hsq := Real.sqrt_le_sqrt hθ_le
      have h1 : γ ≤ 2 * (θb + (29 / 25 : ℝ) * Real.sqrt θb) / (1 - θb) :=
        div_le_div₀ (by linarith [hθb_nn, Real.sqrt_nonneg θb]) (by linarith) h1mθb (by linarith)
      have heq : 1 + 2 * (θb + (29 / 25 : ℝ) * Real.sqrt θb) / (1 - θb) =
          (1 + θb + (58 / 25 : ℝ) * Real.sqrt θb) / (1 - θb) := by field_simp [h1mθb.ne']; ring
      linarith
    have hcore : (1 - v ^ 2) * ((1 + θb + (58 / 25 : ℝ) * Real.sqrt θb) * (1 + 8 * θb)) ≤
        (1 - θb) ^ 2 := bridge_R1_even_core (Nat.cast_nonneg _) hR1_R hDv_pos hDth_pos
    have h1mθb_sq : 0 < (1 - θb) ^ 2 := sq_pos_of_pos h1mθb
    have hmul := mul_le_mul h1pγ h1pδ
      (by linarith [div_nonneg (by linarith : 0 ≤ 9 * θmax) h1mθ.le])
      (div_nonneg (by linarith [hθb_nn, Real.sqrt_nonneg θb]) h1mθb.le)
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ (1 - v ^ 2) * (((1 + θb + (58 / 25 : ℝ) * Real.sqrt θb) / (1 - θb)) *
            ((1 + 8 * θb) / (1 - θb))) := mul_le_mul_of_nonneg_left hmul h1mv2.le
      _ = (1 - v ^ 2) * ((1 + θb + (58 / 25 : ℝ) * Real.sqrt θb) * (1 + 8 * θb)) /
            (1 - θb) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - θb) ^ 2 / (1 - θb) ^ 2 := div_le_div_of_nonneg_right hcore h1mθb_sq.le
      _ = 1 := div_self h1mθb_sq.ne'
  · -- Odd-leaf branch (`r` odd, `3 ≤ r`, `2 * kmax = 2 * t - 1 - r`)
    have hrodd : r % 2 = 1 := by
      by_contra hne; have hev : r % 2 = 0 := by omega
      apply hbr; simp [β, hev]
    have hr3 : 3 ≤ r := by omega
    have hr3_R : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr3
    set Nth3 : ℝ := 17 * (2 * (t : ℝ) - 1 - (r : ℝ))
    set θodd : ℝ := Nth3 / Dth
    set S1 : ℝ := 7 * ((r : ℝ) + 1)
    have hS1_p : 0 < S1 := by dsimp [S1]; positivity
    have hθ_odd_le : θmax ≤ θodd := by
      have hden1 : (0 : ℝ) < ((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) :=
        mul_pos (Nat.cast_pos.mpr (by dsimp [kmax]; omega)) (by norm_num)
      dsimp [θmax, θodd, Nth3, Dth]; rw [div_le_div_iff₀ hden1 hDth_pos]
      have hk_eq : 2 * (kmax : ℝ) = 2 * (t : ℝ) - 1 - (r : ℝ) := by
        have : 2 * kmax = 2 * t - 1 - r := by dsimp [kmax]; omega
        have hR : ((2 * kmax : ℕ) : ℝ) = ((2 * t - 1 - r : ℕ) : ℝ) := congrArg Nat.cast this
        push_cast [Nat.cast_sub (show r ≤ 2 * t - 1 by omega),
          Nat.cast_sub (show 1 ≤ 2 * t by omega)] at hR; linarith
      have hsub : ((n - 1 - r - kmax + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - (kmax : ℝ) := by
        have : n - 1 - r - kmax + 1 = n - r - kmax := by dsimp [kmax]; omega
        rw [this, Nat.cast_sub (by dsimp [kmax]; omega), Nat.cast_sub (by omega)]
      rw [hsub]; nlinarith only [hbridge_R, hk_eq, Nat.cast_nonneg (α := ℝ) kmax]
    have hθodd_nn : 0 ≤ θodd := div_nonneg (by dsimp [Nth3]; linarith) hDth_pos.le
    have hθodd_lt : θodd < 1 := by dsimp [θodd, Nth3, Dth]; rw [div_lt_one hDth_pos]; linarith
    have h1mθo : 0 < 1 - θodd := by linarith
    have hβ_le : β ≤ (75 / 116 : ℝ) * Real.sqrt θodd + 2 / S1 := by
      have hβ1 : β = 3 / (4 * (29 / 25 : ℝ)) * Real.sqrt θmax +
          2 / (((r + 1 : ℕ) : ℝ) * ((9 : ℝ) - 2)) := by
        dsimp [β] at hbr ⊢
        simp only [show r % 2 ≠ 0 by omega, ↓reduceIte] at hbr ⊢
        exact max_eq_right (le_of_not_ge (fun h ↦ hbr (max_le le_rfl h)))
      rw [hβ1]
      have hsq := Real.sqrt_le_sqrt hθ_odd_le
      have hS1_eq : ((r + 1 : ℕ) : ℝ) * ((9 : ℝ) - 2) = S1 := by dsimp [S1]; push_cast; ring
      rw [hS1_eq]; linarith
    have h1pδ : 1 + δ ≤ (1 + 8 * θodd) / (1 - θodd) := by
      have h1 : δ ≤ 9 * θodd / (1 - θodd) :=
        div_le_div₀ (by linarith) (by linarith) h1mθo (by linarith)
      have heq : 1 + 9 * θodd / (1 - θodd) = (1 + 8 * θodd) / (1 - θodd) := by
        field_simp [h1mθo.ne']; ring
      linarith
    have h1pγ : 1 + γ ≤ (1 + θodd + 4 / S1 + (75 / 58 : ℝ) * Real.sqrt θodd) / (1 - θodd) := by
      have h2S1 : 0 ≤ 2 / S1 := div_nonneg (by norm_num) hS1_p.le
      have h1 : γ ≤ 2 * (θodd + (75 / 116 : ℝ) * Real.sqrt θodd + 2 / S1) / (1 - θodd) :=
        div_le_div₀ (by linarith [hθodd_nn, Real.sqrt_nonneg θodd, h2S1]) (by linarith) h1mθo
          (by linarith)
      have heq : 1 + 2 * (θodd + (75 / 116 : ℝ) * Real.sqrt θodd + 2 / S1) / (1 - θodd) =
          (1 + θodd + 4 / S1 + (75 / 58 : ℝ) * Real.sqrt θodd) / (1 - θodd) := by
        field_simp [h1mθo.ne', hS1_p.ne']; ring
      linarith
    have hcore : (1 - v ^ 2) * ((1 + θodd + 4 / S1 + (75 / 58 : ℝ) * Real.sqrt θodd) *
        (1 + 8 * θodd)) ≤ (1 - θodd) ^ 2 :=
      bridge_R1_odd_core hr3_R hR1_R hDv_pos hDth_pos
    have h1mθo_sq : 0 < (1 - θodd) ^ 2 := sq_pos_of_pos h1mθo
    have h4S1 : 0 ≤ 4 / S1 := div_nonneg (by norm_num) hS1_p.le
    have hmul := mul_le_mul h1pγ h1pδ
      (by linarith [div_nonneg (by linarith : 0 ≤ 9 * θmax) h1mθ.le])
      (div_nonneg (by linarith [hθodd_nn, Real.sqrt_nonneg θodd, h4S1]) h1mθo.le)
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ (1 - v ^ 2) * (((1 + θodd + 4 / S1 + (75 / 58 : ℝ) * Real.sqrt θodd) / (1 - θodd)) *
            ((1 + 8 * θodd) / (1 - θodd))) := mul_le_mul_of_nonneg_left hmul h1mv2.le
      _ = (1 - v ^ 2) * ((1 + θodd + 4 / S1 + (75 / 58 : ℝ) * Real.sqrt θodd) * (1 + 8 * θodd)) /
            (1 - θodd) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - θodd) ^ 2 / (1 - θodd) ^ 2 := div_le_div_of_nonneg_right hcore h1mθo_sq.le
      _ = 1 := div_self h1mθo_sq.ne'

private lemma bridge_riccati_R2 {n t r : ℕ} (ht : 2 ≤ t) (hr2 : 2 ≤ r) (hlo : 3 * t ≤ 10 * r)
    (hhi : r ≤ t) (hbridge : 72 * t < 17 * n) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      (19 * (t : ℝ) - 9 * (r : ℝ)) / (26 * (t : ℝ) - 10 * (r : ℝ)) ≤
        lloydSum 9 n t (r + 1) / lloydSum 9 n t r := by
  have hlo_R : 3 * (t : ℝ) ≤ 10 * (r : ℝ) := by exact_mod_cast hlo
  have hhi_R : (r : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hhi
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  refine bridge_riccati_of_num_nonpos ht (by omega) (by omega) hbridge
    (by linarith) (by linarith) (by linarith)
    (Nu := 7 * (t : ℝ) - (r : ℝ)) (Du := 178 * (t : ℝ) - 82 * (r : ℝ))
    (by ring) (by ring) ?_
  have he := bridge_e_nonneg hbridge
  set e : ℝ := 17 * (n : ℝ) - 72 * (t : ℝ) - 1
  set a : ℝ := 10 * (r : ℝ) - 3 * (t : ℝ)
  set b : ℝ := (t : ℝ) - (r : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hcert : -(40817 / 2 : ℝ) * (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
        (7 * (t : ℝ) - (r : ℝ)) ^ 2 -
      (8 * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
        (7 * (t : ℝ) - (r : ℝ)) * (178 * (t : ℝ) - 82 * (r : ℝ)) +
      (t : ℝ) ^ 2 * (178 * (t : ℝ) - 82 * (r : ℝ)) ^ 2) =
      879844 * b ^ 2 + 96651520 * b ^ 3 + 13661190 * b ^ 4 + 157584 * a * b +
      26199712 * a * b ^ 2 + 1055799 * a * b ^ 3 + 7056 * a ^ 2 + 2359056 * a ^ 2 * b +
      146088 * a ^ 2 * b ^ 2 + 70560 * a ^ 3 + 30672 * a ^ 3 * b + 1296 * a ^ 4 +
      879844 * e * b ^ 2 + 27520920 * e * b ^ 3 + 157584 * e * a * b +
      6905052 * e * a * b ^ 2 + 7056 * e * a ^ 2 + 566496 * e * a ^ 2 * b +
      15120 * e * a ^ 3 := by
    have hreq : (r : ℝ) = (a + 3 * b) / 7 := by dsimp [a, b]; ring
    have hteq : (t : ℝ) = (a + 10 * b) / 7 := by dsimp [a, b]; ring
    have hneq : (n : ℝ) = (72 * ((a + 10 * b) / 7) + e + 1) / 17 := by
      dsimp [e]; rw [← hteq]; ring
    rw [hneq, hreq, hteq]; ring
  have hnn : 0 ≤ -(40817 / 2 : ℝ) * (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
        (7 * (t : ℝ) - (r : ℝ)) ^ 2 -
      (8 * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
        (7 * (t : ℝ) - (r : ℝ)) * (178 * (t : ℝ) - 82 * (r : ℝ)) +
      (t : ℝ) ^ 2 * (178 * (t : ℝ) - 82 * (r : ℝ)) ^ 2) := by rw [hcert]; positivity
  linarith

private lemma bridge_riccati_R3 {n t r : ℕ} (ht : 2 ≤ t) (hlo : t < r) (hhi : 5 * r ≤ 9 * t)
    (hbridge : 72 * t < 17 * n) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      (37 * (t : ℝ) - 17 * (r : ℝ)) / (51 * (t : ℝ) - 19 * (r : ℝ)) ≤
        lloydSum 9 n t (r + 1) / lloydSum 9 n t r := by
  have hlo_R : (t : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlo
  have hhi_R : 5 * (r : ℝ) ≤ 9 * (t : ℝ) := by exact_mod_cast hhi
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  refine bridge_riccati_of_num_nonpos ht (by omega) (by omega) hbridge
    (by linarith) (by linarith) (by linarith)
    (Nu := 14 * (t : ℝ) - 2 * (r : ℝ)) (Du := 347 * (t : ℝ) - 155 * (r : ℝ))
    (by ring) (by ring) ?_
  have he := bridge_e_nonneg hbridge
  set e : ℝ := 17 * (n : ℝ) - 72 * (t : ℝ) - 1
  set a : ℝ := (r : ℝ) - (t : ℝ) - 1
  set b : ℝ := 9 * (t : ℝ) - 5 * (r : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hcert : -(272 : ℝ) * (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
        (14 * (t : ℝ) - 2 * (r : ℝ)) ^ 2 -
      (8 * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
        (14 * (t : ℝ) - 2 * (r : ℝ)) * (347 * (t : ℝ) - 155 * (r : ℝ)) +
      (t : ℝ) ^ 2 * (347 * (t : ℝ) - 155 * (r : ℝ)) ^ 2) =
      1745667 + 1527686 * b + 382971 * b ^ 2 + 32688 * b ^ 3 + 648 * b ^ 4 + 5302444 * a +
      3421138 * a * b + 499926 * a * b ^ 2 + 12528 * a * b ^ 3 + 5454962 * a ^ 2 +
      2269202 * a ^ 2 * b + 118107 * a ^ 2 * b ^ 2 + 1985260 * a ^ 3 + 375750 * a ^ 3 * b +
      87075 * a ^ 4 + 171392 * e + 168096 * e * b + 48384 * e * b ^ 2 + 4320 * e * b ^ 3 +
      492544 * e * a + 326208 * e * a * b + 47232 * e * a * b ^ 2 + 470912 * e * a ^ 2 +
      158112 * e * a ^ 2 * b + 149760 * e * a ^ 3 := by
    have hteq : (t : ℝ) = (5 * (a + 1) + b) / 4 := by dsimp [a, b]; ring
    have hreq : (r : ℝ) = (9 * (a + 1) + b) / 4 := by dsimp [a, b]; ring
    have hneq : (n : ℝ) = (72 * ((5 * (a + 1) + b) / 4) + e + 1) / 17 := by
      dsimp [e]; rw [← hteq]; ring
    rw [hneq, hreq, hteq]; ring
  have hnn : 0 ≤ -(272 : ℝ) * (8 * ((n : ℝ) - 2 - (t : ℝ) + 2) * ((t : ℝ) - 1) *
        (14 * (t : ℝ) - 2 * (r : ℝ)) ^ 2 -
      (8 * ((n : ℝ) - 2) - 9 * ((r : ℝ) - 1) - 7 * ((t : ℝ) - 1)) * (t : ℝ) *
        (14 * (t : ℝ) - 2 * (r : ℝ)) * (347 * (t : ℝ) - 155 * (r : ℝ)) +
      (t : ℝ) ^ 2 * (347 * (t : ℝ) - 155 * (r : ℝ)) ^ 2) := by rw [hcert]; positivity
  linarith

/-- **Regime `R3a` (`5 * t ≤ 3 * r`, `5 * r ≤ 9 * t`)**: pure tail bound against `v₃`. -/
private lemma bridge_step_R3a {n t r : ℕ} (ht : 2 ≤ t) (hhi : 5 * r ≤ 9 * t) (h3a : 5 * t ≤ 3 * r)
    (hbridge : 72 * t < 17 * n) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  have hL := bridge_riccati_R3 ht (by omega) hhi hbridge
  have hbridge_R : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhi_R : 5 * (r : ℝ) ≤ 9 * (t : ℝ) := by exact_mod_cast hhi
  set kmax : ℕ := t - (r + 1) / 2
  set θmax : ℝ := (kmax : ℝ) / (((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1))
  set thm_ub : ℝ := 17 * (2 * (t : ℝ) - (r : ℝ)) / (8 * (110 * (t : ℝ) - 17 * (r : ℝ)))
  have hDtm_pos : 0 < 8 * (110 * (t : ℝ) - 17 * (r : ℝ)) := by linarith
  have hθ_le : θmax ≤ thm_ub := bridge_theta_max_le ht (by omega) hbridge
  have hthm_lt : thm_ub < 1 := by
    dsimp [thm_ub]; rw [div_lt_one hDtm_pos]; linarith
  have htail := twoBallInter_ratio_tail (Q := 9) (n := n) (t := t) (s := r)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa only [Nat.cast_ofNat] using hθ_le.trans_lt hthm_lt)
  simp only [Nat.cast_ofNat] at htail
  set v : ℝ := (37 * (t : ℝ) - 17 * (r : ℝ)) / (51 * (t : ℝ) - 19 * (r : ℝ))
  have hDv_pos : 0 < 51 * (t : ℝ) - 19 * (r : ℝ) := by linarith
  have hv_pos : 0 < v := div_pos (by linarith) hDv_pos
  refine ⟨hL.1, hL.2.1, qutrit_bridge_step_of_v hv_pos hL.1 hL.2.1
    hL.2.2 htail.1 (htail.2.trans ?_)⟩
  set η : ℝ := ((2 * t - r : ℕ) : ℝ) / (((r - t + 1 : ℕ) : ℝ) * ((9 : ℝ) - 2))
  set φ : ℝ := ((2 * t - r : ℕ) : ℝ) * ((2 * t - r - 1 : ℕ) : ℝ) /
    ((((r - t + 1 : ℕ) : ℝ) ^ 2) * ((9 : ℝ) - 2) ^ 2)
  set γ : ℝ := 2 * (φ + η) / (1 - θmax)
  set δ : ℝ := (9 : ℝ) * φ / (1 - θmax)
  have h1mθ : 0 < 1 - θmax := by linarith [hθ_le.trans_lt hthm_lt]
  have h1mthm : 0 < 1 - thm_ub := by linarith
  have h1mv2 : 0 < 1 - v ^ 2 := by
    have : v < 1 := (div_lt_one hDv_pos).mpr (by
      have : (t : ℝ) < (r : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith)
    nlinarith
  suffices hprod : (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤ 1 by
    have hgd : 0 < (1 + γ) * (1 + δ) := by
      have hγ_nn : 0 ≤ γ := by dsimp [γ, φ, η]; positivity
      have hδ_nn : 0 ≤ δ := by dsimp [δ, φ]; positivity
      exact mul_pos (by linarith) (by linarith)
    have h1 : 1 - v ^ 2 ≤ 1 / ((1 + γ) * (1 + δ)) := by rw [le_div_iff₀ hgd]; linarith
    linarith
  set ηu : ℝ := (2 * (t : ℝ) - (r : ℝ)) / (7 * ((r : ℝ) - (t : ℝ)))
  have hrt_pos : (0 : ℝ) < (r : ℝ) - (t : ℝ) := by
    have htr : t < r := by omega
    exact sub_pos.mpr (Nat.cast_lt.mpr htr)
  have hηu_nn : 0 ≤ ηu := div_nonneg
    (by linarith [show (r : ℝ) ≤ 2 * (t : ℝ) by exact_mod_cast (show r ≤ 2 * t by omega)])
    (by linarith)
  have hη_le : η ≤ ηu := by
    dsimp [η, ηu]
    have hsub1 : ((2 * t - r : ℕ) : ℝ) = 2 * (t : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((r - t + 1 : ℕ) : ℝ) = (r : ℝ) - (t : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub1, hsub2, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [show (r : ℝ) ≤ 2 * (t : ℝ) by exact_mod_cast (show r ≤ 2 * t by omega)]
  have hφ_le : φ ≤ ηu ^ 2 := by
    have h1 : φ ≤ η ^ 2 := by
      dsimp [φ, η]; rw [div_pow, mul_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [sq]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact Nat.cast_le.mpr (Nat.sub_le _ _)
    exact h1.trans (pow_le_pow_left₀ (by dsimp [η]; positivity) hη_le 2)
  have hγ_le : 1 + γ ≤ (1 - thm_ub + 2 * (ηu ^ 2 + ηu)) / (1 - thm_ub) := by
    have h1 : γ ≤ 2 * (ηu ^ 2 + ηu) / (1 - thm_ub) :=
      div_le_div₀ (by linarith [hηu_nn, sq_nonneg ηu]) (by linarith) h1mthm (by linarith)
    have heq : 1 + 2 * (ηu ^ 2 + ηu) / (1 - thm_ub) =
        (1 - thm_ub + 2 * (ηu ^ 2 + ηu)) / (1 - thm_ub) := by field_simp [h1mthm.ne']
    linarith
  have hδ_le : 1 + δ ≤ (1 - thm_ub + 9 * ηu ^ 2) / (1 - thm_ub) := by
    have h1 : δ ≤ 9 * ηu ^ 2 / (1 - thm_ub) :=
      div_le_div₀ (by positivity) (by linarith) h1mthm (by linarith)
    have heq : 1 + 9 * ηu ^ 2 / (1 - thm_ub) = (1 - thm_ub + 9 * ηu ^ 2) / (1 - thm_ub) := by
      field_simp [h1mthm.ne']
    linarith
  -- Homogeneous 1-var certificate on `t / r ∈ [5/9, 3/5]`
  set p : ℝ := 9 * (3 * (r : ℝ) - 5 * (t : ℝ))
  set q : ℝ := 5 * (9 * (t : ℝ) - 5 * (r : ℝ))
  have hp : 0 ≤ p := by
    have : 5 * (t : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast h3a
    dsimp [p]; linarith
  have hq : 0 ≤ q := by
    have : 5 * (r : ℝ) ≤ 9 * (t : ℝ) := by exact_mod_cast hhi
    dsimp [q]; linarith
  have hcore : (1 - v ^ 2) * ((1 - thm_ub + 2 * (ηu ^ 2 + ηu)) * (1 - thm_ub + 9 * ηu ^ 2)) ≤
      (1 - thm_ub) ^ 2 := by
    set Dx := 45 * (p + q)
    set Nx := 25 * p + 27 * q
    have hDx_eq : Dx = 90 * (r : ℝ) := by dsimp [Dx, p, q]; ring
    have hNx_eq : Nx = 90 * (t : ℝ) := by dsimp [Nx, p, q]; ring
    set Nv := 37 * Nx - 17 * Dx
    set Dv := 51 * Nx - 19 * Dx
    set Ntm := 17 * (2 * Nx - Dx)
    set Dtm := 8 * (110 * Nx - 17 * Dx)
    set Ne := 2 * Nx - Dx
    set De := 7 * (Dx - Nx)
    have hDe_pos : 0 < De := by dsimp [De]; rw [hDx_eq, hNx_eq]; linarith
    have hDv_p : 0 < Dv := by dsimp [Dv]; rw [hDx_eq, hNx_eq]; linarith
    have hDtm_p : 0 < Dtm := by dsimp [Dtm]; rw [hDx_eq, hNx_eq]; linarith
    have hpoly : 0 ≤ (Dtm - Ntm) ^ 2 * Dv ^ 2 * De ^ 4 -
        (Dv ^ 2 - Nv ^ 2) * ((Dtm - Ntm) * De ^ 2 + 2 * Dtm * (Ne ^ 2 + Ne * De)) *
          ((Dtm - Ntm) * De ^ 2 + 9 * Dtm * Ne ^ 2) := by
      have hcert : (Dtm - Ntm) ^ 2 * Dv ^ 2 * De ^ 4 -
          (Dv ^ 2 - Nv ^ 2) * ((Dtm - Ntm) * De ^ 2 + 2 * Dtm * (Ne ^ 2 + Ne * De)) *
            ((Dtm - Ntm) * De ^ 2 + 9 * Dtm * Ne ^ 2) =
          (576 : ℝ) * (1270713328253811729 * q ^ 8 + 12388170339636158970 * p * q ^ 7 +
            49479321886733892825 * p ^ 2 * q ^ 6 + 108107757806989905000 * p ^ 3 * q ^ 5 +
            143011409219433135000 * p ^ 4 * q ^ 4 + 118125838195285275000 * p ^ 5 * q ^ 3 +
            59768089003666125000 * p ^ 6 * q ^ 2 + 16989970882122500000 * p ^ 7 * q +
            2082204817225000000 * p ^ 8) := by
        dsimp [Dtm, Ntm, Dv, Nv, Ne, De, Nx, Dx]; ring
      rw [hcert]; positivity
    have hv_e : 1 - v ^ 2 = (Dv ^ 2 - Nv ^ 2) / Dv ^ 2 := by
      have hvv : v = Nv / Dv := by
        dsimp [v, Dv, Nv]; rw [hNx_eq, hDx_eq]
        rw [show 37 * (90 * (t : ℝ)) - 17 * (90 * (r : ℝ)) = 90 * (37 * (t : ℝ) - 17 * (r : ℝ))
          by ring,
          show 51 * (90 * (t : ℝ)) - 19 * (90 * (r : ℝ)) = 90 * (51 * (t : ℝ) - 19 * (r : ℝ))
          by ring, mul_div_mul_left _ _ (by norm_num)]
      rw [hvv, div_pow, eq_div_iff (sq_pos_of_pos hDv_p).ne', sub_mul, one_mul,
        div_mul_cancel₀ _ (sq_pos_of_pos hDv_p).ne']
    have htm_e : thm_ub = Ntm / Dtm := by
      dsimp [thm_ub, Ntm, Dtm]; rw [hNx_eq, hDx_eq]
      rw [show 17 * (2 * (90 * (t : ℝ)) - 90 * (r : ℝ)) = 90 * (17 * (2 * (t : ℝ) - (r : ℝ)))
        by ring,
        show 8 * (110 * (90 * (t : ℝ)) - 17 * (90 * (r : ℝ))) =
          90 * (8 * (110 * (t : ℝ) - 17 * (r : ℝ))) by ring,
        mul_div_mul_left _ _ (by norm_num)]
    have hη_e : ηu = Ne / De := by
      dsimp [ηu, Ne, De]; rw [hNx_eq, hDx_eq]
      rw [show 2 * (90 * (t : ℝ)) - 90 * (r : ℝ) = 90 * (2 * (t : ℝ) - (r : ℝ)) by ring,
        show 7 * (90 * (r : ℝ) - 90 * (t : ℝ)) = 90 * (7 * ((r : ℝ) - (t : ℝ))) by ring,
        mul_div_mul_left _ _ (by norm_num)]
    have hdiff : (1 - thm_ub) ^ 2 - (1 - v ^ 2) * ((1 - thm_ub + 2 * (ηu ^ 2 + ηu)) *
        (1 - thm_ub + 9 * ηu ^ 2)) =
        ((Dtm - Ntm) ^ 2 * Dv ^ 2 * De ^ 4 -
          (Dv ^ 2 - Nv ^ 2) * ((Dtm - Ntm) * De ^ 2 + 2 * Dtm * (Ne ^ 2 + Ne * De)) *
            ((Dtm - Ntm) * De ^ 2 + 9 * Dtm * Ne ^ 2)) / (Dv ^ 2 * Dtm ^ 2 * De ^ 4) := by
      rw [hv_e, htm_e, hη_e]; field_simp [hDv_p.ne', hDtm_p.ne', hDe_pos.ne']
    linarith [div_nonneg hpoly (show 0 ≤ Dv ^ 2 * Dtm ^ 2 * De ^ 4 by positivity)]
  have h1mthm_sq : 0 < (1 - thm_ub) ^ 2 := sq_pos_of_pos h1mthm
  have hδ_nn : 0 ≤ 1 + δ := by
    have hφ_nn : 0 ≤ φ := by dsimp [φ]; positivity
    have h9φ : 0 ≤ 9 * φ := by linarith
    have hδ0 : 0 ≤ δ := div_nonneg h9φ h1mθ.le
    linarith
  have hmul := mul_le_mul hγ_le hδ_le hδ_nn
    (div_nonneg (by linarith [h1mthm, hηu_nn, sq_nonneg ηu]) h1mthm.le)
  calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
      ≤ (1 - v ^ 2) * (((1 - thm_ub + 2 * (ηu ^ 2 + ηu)) / (1 - thm_ub)) *
          ((1 - thm_ub + 9 * ηu ^ 2) / (1 - thm_ub))) := mul_le_mul_of_nonneg_left hmul h1mv2.le
    _ = (1 - v ^ 2) * ((1 - thm_ub + 2 * (ηu ^ 2 + ηu)) * (1 - thm_ub + 9 * ηu ^ 2)) /
          (1 - thm_ub) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
    _ ≤ (1 - thm_ub) ^ 2 / (1 - thm_ub) ^ 2 := div_le_div_of_nonneg_right hcore h1mthm_sq.le
    _ = 1 := div_self h1mthm_sq.ne'

/-- **Regime `R4` (`5 * r > 9 * t`, `r < 2 * t`)**: pure tail upper bound `c(r+1)/c(r) ≤ 25/289`,
which is strictly below both `(5/17)^2 = 25/289` and `(557/746)^2`. -/
private lemma bridge_ratio_R4 {n t r : ℕ} (ht : 2 ≤ t) (hR4 : 9 * t < 5 * r) (hrt : r < 2 * t)
    (hbridge : 72 * t < 17 * n) :
    0 < (twoBallInter 9 n t r : ℝ) ∧
      (twoBallInter 9 n t (r + 1) : ℝ) / (twoBallInter 9 n t r : ℝ) ≤ (5 / 17 : ℝ) ^ 2 := by
  have hbridge_R : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
  have hR4_R : 9 * (t : ℝ) < 5 * (r : ℝ) := by exact_mod_cast hR4
  set kmax : ℕ := t - (r + 1) / 2
  set θmax : ℝ := (kmax : ℝ) / (((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1))
  have hθ_le : θmax ≤ 1 / 160 := by
    have h1 := bridge_theta_max_le ht hrt hbridge
    have hrt_R : (r : ℝ) < 2 * (t : ℝ) := by exact_mod_cast hrt
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : 0 < 8 * (110 * (t : ℝ) - 17 * (r : ℝ)) := by linarith
    have h2 : 17 * (2 * (t : ℝ) - (r : ℝ)) / (8 * (110 * (t : ℝ) - 17 * (r : ℝ))) ≤ 1 / 160 := by
      rw [div_le_div_iff₀ hden (by norm_num)]; linarith
    exact h1.trans h2
  have htail := twoBallInter_ratio_tail (Q := 9) (n := n) (t := t) (s := r)
    (by omega) (by omega) (by omega) hrt (by omega)
    (by simpa only [Nat.cast_ofNat] using hθ_le.trans_lt (by norm_num))
  simp only [Nat.cast_ofNat] at htail
  refine ⟨htail.1, htail.2.trans ?_⟩
  set η : ℝ := ((2 * t - r : ℕ) : ℝ) / (((r - t + 1 : ℕ) : ℝ) * ((9 : ℝ) - 2))
  set φ : ℝ := ((2 * t - r : ℕ) : ℝ) * ((2 * t - r - 1 : ℕ) : ℝ) /
    ((((r - t + 1 : ℕ) : ℝ) ^ 2) * ((9 : ℝ) - 2) ^ 2)
  set γ : ℝ := 2 * (φ + η) / (1 - θmax)
  set δ : ℝ := (9 : ℝ) * φ / (1 - θmax)
  have hη_le : η ≤ 1 / 28 := by
    dsimp [η]
    have hsub1 : ((2 * t - r : ℕ) : ℝ) = 2 * (t : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((r - t + 1 : ℕ) : ℝ) = (r : ℝ) - (t : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub1, hsub2, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hφ_le : φ ≤ (1 / 28 : ℝ) ^ 2 := by
    have h1 : φ ≤ η ^ 2 := by
      dsimp [φ, η]; rw [div_pow, mul_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)
    exact h1.trans (pow_le_pow_left₀ (by dsimp [η]; positivity) hη_le 2)
  have h1mθ : (159 / 160 : ℝ) ≤ 1 - θmax := by linarith
  have hγ_le : γ ≤ 2 * ((1 / 28 : ℝ) ^ 2 + 1 / 28) / (159 / 160) :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num) h1mθ
  have hδ_le : δ ≤ 9 * (1 / 28 : ℝ) ^ 2 / (159 / 160) :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num) h1mθ
  have hη_nn : 0 ≤ η := by dsimp [η]; positivity
  have hφ_nn : 0 ≤ φ := by dsimp [φ]; positivity
  have hγ_nn : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
  have hδ_nn : 0 ≤ δ := div_nonneg (by linarith) (by linarith)
  have hgd_pos : 0 < (1 + γ) * (1 + δ) := mul_pos (by linarith) (by linarith)
  have hprod : (1 + γ) * (1 + δ) ≤ 289 / 264 := by
    have h1 : 1 + γ ≤ 1 + 2 * ((1 / 28 : ℝ) ^ 2 + 1 / 28) / (159 / 160) := by linarith
    have h2 : 1 + δ ≤ 1 + 9 * (1 / 28 : ℝ) ^ 2 / (159 / 160) := by linarith
    have hm := mul_le_mul h1 h2 (by linarith) (by norm_num)
    norm_num at hm ⊢; linarith
  have hinv : (264 / 289 : ℝ) ≤ 1 / ((1 + γ) * (1 + δ)) := by
    rw [div_le_div_iff₀ (by norm_num) hgd_pos]; linarith
  change 1 - 1 / ((1 + γ) * (1 + δ)) ≤ (5 / 17 : ℝ) ^ 2
  linarith [hinv, show (1 : ℝ) - 264 / 289 = (5 / 17 : ℝ) ^ 2 by norm_num]

end ContinuousRegimes


/-! ### 5. Unified Bulk Separation Step and Main Bulk Theorem -/

section BulkAssembly

private lemma bridge_R2_std {n t r a₀ ah_n ah_d : ℕ} {f_edge eta_c phi_c : ℝ}
    (ht : 2 ≤ t) (hr2 : 2 ≤ r) (hlo : 3 * t < 10 * r) (hhi : r ≤ t) (hbridge : 72 * t < 17 * n)
    (ha0_hi : 2 * a₀ ≤ r) (hah_d : 0 < ah_d) (hah_lt : ah_n < ah_d)
    (ha0_rat : ah_d * a₀ ≤ ah_n * r)
    (hf_nn : 0 ≤ f_edge)
    (hf_le : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ f_edge)
    (heta_nn : 0 ≤ eta_c)
    (heta_le : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ eta_c)
    (hphi_nn : 0 ≤ phi_c)
    (hphi_le : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
      ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ phi_c)
    (hcerts : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      BucketCert (ah_n : ℝ) (ah_d : ℝ) 1 1 10 3 19 9 26 10 f_edge eta_c phi_c p q) :
    0 < (twoBallInter 9 n t r : ℝ) ∧
      (twoBallInter 9 n t (r + 1) : ℝ) / (twoBallInter 9 n t r : ℝ) ≤
        ((19 * (t : ℝ) - 9 * (r : ℝ)) / (26 * (t : ℝ) - 10 * (r : ℝ))) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhi_R : (r : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hhi
  exact bridge_split_ratio_of_bucket (a₀ := a₀) (ah_n := ah_n) (ah_d := ah_d)
    (xlo_n := 1) (xlo_d := 1) (xhi_n := 10) (xhi_d := 3)
    (f_edge := f_edge) (eta_c := eta_c) (phi_c := phi_c)
    (av := 19) (bv := 9) (cv := 26) (dv := 10)
    ht hr2 (by omega) hbridge ha0_hi hah_d hah_lt ha0_rat
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (Nat.mul_le_mul (Nat.sub_le ah_d ah_n) hhi)
    hf_nn hf_le heta_nn heta_le hphi_nn hphi_le
    (by linarith) (by linarith) (by linarith)
    (by simpa only [Nat.cast_ofNat, Nat.cast_one] using hcerts)

private lemma bridge_R3b_std {n t r a₀ ah_n ah_d : ℕ} {f_edge eta_c phi_c : ℝ}
    (ht : 2 ≤ t) (hr2 : 2 ≤ r) (hlo : t < r) (h3b : 3 * r < 5 * t) (hbridge : 72 * t < 17 * n)
    (ha0_hi : 2 * a₀ ≤ r) (hah_d : 0 < ah_d) (hah_lt : ah_n < ah_d)
    (ha0_rat : ah_d * a₀ ≤ ah_n * r) (ht0_nn : (ah_d - ah_n) * r ≤ ah_d * t)
    (hf_nn : 0 ≤ f_edge)
    (hf_le : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ f_edge)
    (heta_nn : 0 ≤ eta_c)
    (heta_le : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ eta_c)
    (hphi_nn : 0 ≤ phi_c)
    (hphi_le : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
      ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ phi_c)
    (hcerts : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      BucketCert (ah_n : ℝ) (ah_d : ℝ) 3 5 1 1 37 17 51 19 f_edge eta_c phi_c p q) :
    0 < (twoBallInter 9 n t r : ℝ) ∧
      (twoBallInter 9 n t (r + 1) : ℝ) / (twoBallInter 9 n t r : ℝ) ≤
        ((37 * (t : ℝ) - 17 * (r : ℝ)) / (51 * (t : ℝ) - 19 * (r : ℝ))) ^ 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo_R : (t : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hlo
  have hhi_R : 5 * (r : ℝ) ≤ 9 * (t : ℝ) := by exact_mod_cast (show 5 * r ≤ 9 * t by omega)
  exact bridge_split_ratio_of_bucket (a₀ := a₀) (ah_n := ah_n) (ah_d := ah_d)
    (xlo_n := 3) (xlo_d := 5) (xhi_n := 1) (xhi_d := 1)
    (f_edge := f_edge) (eta_c := eta_c) (phi_c := phi_c)
    (av := 37) (bv := 17) (cv := 51) (dv := 19)
    ht hr2 (by omega) hbridge ha0_hi hah_d hah_lt ha0_rat
    (by omega) (by omega) (by omega) (by omega) (by omega) ht0_nn
    hf_nn hf_le heta_nn heta_le hphi_nn hphi_le
    (by linarith) (by linarith) (by linarith)
    (by simpa only [Nat.cast_ofNat, Nat.cast_one] using hcerts)

private lemma bridge_ge36_bounds {r : ℕ} (hr36 : 36 ≤ r) :
    let a₀ := 4 * r / 9
    2 * a₀ ≤ r ∧ 9 * a₀ ≤ 4 * r ∧
      ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 6 / 5 ∧
      ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 52 / 1015 ∧
      ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
        ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 2236 / 1030225 := by
  dsimp only
  set a₀ := 4 * r / 9
  have ha0_hi : 2 * a₀ ≤ r := by dsimp [a₀]; omega
  have ha0_rat : 9 * a₀ ≤ 4 * r := by dsimp [a₀]; omega
  have ha0_ge : 4 * r ≤ 9 * a₀ + 8 := by dsimp [a₀]; omega
  clear_value a₀
  refine ⟨ha0_hi, ha0_rat, ?_, ?_, ?_⟩
  · have hd4 : 4 ≤ r - 2 * a₀ := by omega
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
    have hR : (4 : ℝ) ≤ ((r - 2 * a₀ : ℕ) : ℝ) := Nat.cast_le.mpr hd4
    have h2 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) = ((r - 2 * a₀ : ℕ) : ℝ) + 2 := by push_cast; ring
    have h1 : ((r - 2 * a₀ + 1 : ℕ) : ℝ) = ((r - 2 * a₀ : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h2, h1]; linarith
  · rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)) (by norm_num)]
    have hnat : (r - 2 * a₀) * 1015 ≤ 52 * ((a₀ + 1) * 7) := by omega
    have hR : ((r - 2 * a₀ : ℕ) : ℝ) * 1015 ≤ 52 * (((a₀ + 1 : ℕ) : ℝ) * 7) := by
      exact_mod_cast hnat
    exact hR
  · rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) (by norm_num))
      (by norm_num)]
    have ha0_16 : 16 ≤ a₀ := by omega
    have h1 : (r - 2 * a₀) * 1015 ≤ 52 * ((a₀ + 1) * 7) := by omega
    have h2 : (r - 2 * a₀ - 1) * 1015 ≤ 43 * ((a₀ + 1) * 7) := by
      have hd : 4 * (r - 2 * a₀ - 1) ≤ a₀ + 4 := by omega
      have h2' : (r - 2 * a₀ - 1) * 145 ≤ 43 * (a₀ + 1) := by omega
      linarith
    have hprod : (r - 2 * a₀) * (r - 2 * a₀ - 1) * 1030225 ≤
        2236 * ((a₀ + 1) ^ 2 * 49) := by
      have hm := Nat.mul_le_mul h1 h2
      have hL : (r - 2 * a₀) * 1015 * ((r - 2 * a₀ - 1) * 1015) =
          (r - 2 * a₀) * (r - 2 * a₀ - 1) * 1030225 := by ring
      have hR' : 52 * ((a₀ + 1) * 7) * (43 * ((a₀ + 1) * 7)) =
          2236 * ((a₀ + 1) ^ 2 * 49) := by ring
      rw [hL, hR'] at hm
      exact hm
    have hR : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) * 1030225 ≤
        2236 * ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) := by exact_mod_cast hprod
    exact hR

private lemma bridge_step_R2_buckets {n t r : ℕ} (ht : 2 ≤ t) (hr3 : 3 ≤ r)
    (hlo : 3 * t < 10 * r) (hhi : r ≤ t) (hbridge : 72 * t < 17 * n)
    (hne4 : r ≠ 4) (hne9 : r ≠ 9) (hne6 : ¬ (r = 6 ∧ t = 19))
    (hne11 : ¬ (r = 11 ∧ 33 ≤ t)) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  have hL := bridge_riccati_R2 ht (by omega) hlo.le hhi hbridge
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhi_R : (r : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hhi
  have hNv : 0 < 19 * (t : ℝ) - 9 * (r : ℝ) := by linarith
  have hDv : 0 < 26 * (t : ℝ) - 10 * (r : ℝ) := by linarith
  have hv_lt : 19 * (t : ℝ) - 9 * (r : ℝ) < 26 * (t : ℝ) - 10 * (r : ℝ) := by linarith
  suffices hc : 0 < (twoBallInter 9 n t r : ℝ) ∧
      (twoBallInter 9 n t (r + 1) : ℝ) / (twoBallInter 9 n t r : ℝ) ≤
        ((19 * (t : ℝ) - 9 * (r : ℝ)) / (26 * (t : ℝ) - 10 * (r : ℝ))) ^ 2 by
    exact ⟨hL.1, hL.2.1, qutrit_bridge_step_of_v (div_pos hNv hDv) hL.1 hL.2.1 hL.2.2 hc.1 hc.2⟩
  by_cases hr36 : 36 ≤ r
  · have hb := bridge_ge36_bounds hr36
    exact bridge_R2_std (a₀ := 4 * r / 9) (ah_n := 4) (ah_d := 9) (f_edge := 6 / 5)
      (eta_c := 52 / 1015) (phi_c := 2236 / 1030225) ht (by omega) hlo hhi hbridge
      hb.1 (by omega) (by omega) hb.2.1 (by norm_num) hb.2.2.1 (by norm_num) hb.2.2.2.1
      (by norm_num) hb.2.2.2.2 (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_Binf)
  · push Not at hr36
    have cB1 (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 7 * a₀ ≤ 3 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 3 / 2)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 1 / 14)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 0) :=
      bridge_R2_std (a₀ := a₀) (ah_n := 3) (ah_d := 7) (f_edge := 3 / 2) (eta_c := 1 / 14)
        (phi_c := 0) ht (by omega) hlo hhi hbridge h1 (by omega) (by omega) h2
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_B1)
    have cB2b (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 9 * a₀ ≤ 4 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 4 / 3)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 2 / 49)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 2 / 2401) :=
      bridge_R2_std (a₀ := a₀) (ah_n := 4) (ah_d := 9) (f_edge := 4 / 3) (eta_c := 2 / 49)
        (phi_c := 2 / 2401) ht (by omega) hlo hhi hbridge h1 (by omega) (by omega) h2
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_B2b)
    have cB3a (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 17 * a₀ ≤ 7 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 5 / 4)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 1 / 14)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 1 / 294) :=
      bridge_R2_std (a₀ := a₀) (ah_n := 7) (ah_d := 17) (f_edge := 5 / 4) (eta_c := 1 / 14)
        (phi_c := 1 / 294) ht (by omega) hlo hhi hbridge h1 (by omega) (by omega) h2
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_B3a)
    have cB3b (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 9 * a₀ ≤ 4 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 5 / 4)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 1 / 21)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 2 / 1323) :=
      bridge_R2_std (a₀ := a₀) (ah_n := 4) (ah_d := 9) (f_edge := 5 / 4) (eta_c := 1 / 21)
        (phi_c := 2 / 1323) ht (by omega) hlo hhi hbridge h1 (by omega) (by omega) h2
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_B3b)
    have cB4a (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 12 * a₀ ≤ 5 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 6 / 5)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 4 / 63)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 4 / 1323) :=
      bridge_R2_std (a₀ := a₀) (ah_n := 5) (ah_d := 12) (f_edge := 6 / 5) (eta_c := 4 / 63)
        (phi_c := 4 / 1323) ht (by omega) hlo hhi hbridge h1 (by omega) (by omega) h2
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_B4a)
    have cBinf (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 9 * a₀ ≤ 4 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 6 / 5)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 52 / 1015)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 2236 / 1030225) :=
      bridge_R2_std (a₀ := a₀) (ah_n := 4) (ah_d := 9) (f_edge := 6 / 5) (eta_c := 52 / 1015)
        (phi_c := 2236 / 1030225) ht (by omega) hlo hhi hbridge h1 (by omega) (by omega) h2
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_Binf)
    interval_cases r
    · exact cB1 1 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact absurd rfl hne4
    · exact cB1 2 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact bridge_split_ratio_of_bucket (a₀ := 2) (ah_n := 1) (ah_d := 3) (xlo_n := 1)
        (xlo_d := 1) (xhi_n := 3) (xhi_d := 1) (f_edge := 4 / 3) (eta_c := 2 / 21)
        (phi_c := 2 / 441) (av := 19) (bv := 9) (cv := 26) (dv := 10) ht (by omega) (by omega)
        hbridge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hNv hDv hv_lt
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using bridge_cert_R2_Br6)
    · exact cB1 3 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact bridge_R2_std (a₀ := 3) (ah_n := 3) (ah_d := 8) (f_edge := 4 / 3) (eta_c := 1 / 14)
        (phi_c := 1 / 392) ht (by omega) hlo hhi hbridge (by omega) (by omega) (by omega)
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_Br8)
    · exact absurd rfl hne9
    · exact bridge_R2_std (a₀ := 4) (ah_n := 5) (ah_d := 12) (f_edge := 4 / 3) (eta_c := 2 / 35)
        (phi_c := 2 / 1225) ht (by omega) hlo hhi hbridge (by omega) (by omega) (by omega)
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_Br10_12)
    · exact bridge_split_ratio_of_bucket (a₀ := 4) (ah_n := 4) (ah_d := 11) (xlo_n := 1)
        (xlo_d := 1) (xhi_n := 32) (xhi_d := 11) (f_edge := 5 / 4) (eta_c := 3 / 35)
        (phi_c := 6 / 1225) (av := 19) (bv := 9) (cv := 26) (dv := 10) ht (by omega) (by omega)
        hbridge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hNv hDv hv_lt
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using bridge_cert_R2_Br11)
    · exact bridge_R2_std (a₀ := 5) (ah_n := 5) (ah_d := 12) (f_edge := 4 / 3) (eta_c := 2 / 35)
        (phi_c := 2 / 1225) ht (by omega) hlo hhi hbridge (by omega) (by omega) (by omega)
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simpa only [Nat.cast_ofNat] using bridge_cert_R2_Br10_12)
    · exact cB3a 5 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB2b 6 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3a 6 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB2b 7 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3a 7 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB2b 8 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 8 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB4a 8 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 9 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB4a 9 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 10 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB4a 10 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 11 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 11 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 12 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 12 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB4a 12 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 13 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 13 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 14 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 14 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 15 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 15 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)

private lemma bridge_step_R3b_buckets {n t r : ℕ} (ht : 2 ≤ t) (hr3 : 3 ≤ r)
    (hlo : t < r) (h3b : 3 * r < 5 * t) (hbridge : 72 * t < 17 * n)
    (hne4 : r ≠ 4) (hne9 : r ≠ 9) (hne6 : ¬ (r = 6 ∧ t = 4))
    (hne8 : ¬ (r = 8 ∧ t = 5)) (hne11 : ¬ (r = 11 ∧ t = 7)) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  have hhi : 5 * r ≤ 9 * t := by omega
  have hL := bridge_riccati_R3 ht hlo hhi hbridge
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhi_R : 5 * (r : ℝ) ≤ 9 * (t : ℝ) := by exact_mod_cast hhi
  have hlo_R : (t : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hlo
  have hNv : 0 < 37 * (t : ℝ) - 17 * (r : ℝ) := by linarith
  have hDv : 0 < 51 * (t : ℝ) - 19 * (r : ℝ) := by linarith
  have hv_lt : 37 * (t : ℝ) - 17 * (r : ℝ) < 51 * (t : ℝ) - 19 * (r : ℝ) := by linarith
  suffices hc : 0 < (twoBallInter 9 n t r : ℝ) ∧
      (twoBallInter 9 n t (r + 1) : ℝ) / (twoBallInter 9 n t r : ℝ) ≤
        ((37 * (t : ℝ) - 17 * (r : ℝ)) / (51 * (t : ℝ) - 19 * (r : ℝ))) ^ 2 by
    exact ⟨hL.1, hL.2.1, qutrit_bridge_step_of_v (div_pos hNv hDv) hL.1 hL.2.1 hL.2.2 hc.1 hc.2⟩
  by_cases hr36 : 36 ≤ r
  · have hb := bridge_ge36_bounds hr36
    exact bridge_R3b_std (a₀ := 4 * r / 9) (ah_n := 4) (ah_d := 9) (f_edge := 6 / 5)
      (eta_c := 52 / 1015) (phi_c := 2236 / 1030225) ht (by omega) hlo h3b hbridge
      hb.1 (by omega) (by omega) hb.2.1 (by omega) (by norm_num) hb.2.2.1 (by norm_num)
      hb.2.2.2.1 (by norm_num) hb.2.2.2.2
      (by simpa only [Nat.cast_ofNat] using bridge_cert_R3b_Binf)
  · push Not at hr36
    have cB1 (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 7 * a₀ ≤ 3 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 3 / 2)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 1 / 14)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 0) :=
      bridge_R3b_std (a₀ := a₀) (ah_n := 3) (ah_d := 7) (f_edge := 3 / 2) (eta_c := 1 / 14)
        (phi_c := 0) ht (by omega) hlo h3b hbridge h1 (by omega) (by omega) h2 (by omega)
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R3b_B1)
    have cB2b (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 9 * a₀ ≤ 4 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 4 / 3)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 2 / 49)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 2 / 2401) :=
      bridge_R3b_std (a₀ := a₀) (ah_n := 4) (ah_d := 9) (f_edge := 4 / 3) (eta_c := 2 / 49)
        (phi_c := 2 / 2401) ht (by omega) hlo h3b hbridge h1 (by omega) (by omega) h2 (by omega)
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R3b_B2b)
    have cB3a (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 17 * a₀ ≤ 7 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 5 / 4)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 1 / 14)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 1 / 294) :=
      bridge_R3b_std (a₀ := a₀) (ah_n := 7) (ah_d := 17) (f_edge := 5 / 4) (eta_c := 1 / 14)
        (phi_c := 1 / 294) ht (by omega) hlo h3b hbridge h1 (by omega) (by omega) h2 (by omega)
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R3b_B3a)
    have cB3b (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 9 * a₀ ≤ 4 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 5 / 4)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 1 / 21)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 2 / 1323) :=
      bridge_R3b_std (a₀ := a₀) (ah_n := 4) (ah_d := 9) (f_edge := 5 / 4) (eta_c := 1 / 21)
        (phi_c := 2 / 1323) ht (by omega) hlo h3b hbridge h1 (by omega) (by omega) h2 (by omega)
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R3b_B3b)
    have cB4a (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 12 * a₀ ≤ 5 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 6 / 5)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 4 / 63)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 4 / 1323) :=
      bridge_R3b_std (a₀ := a₀) (ah_n := 5) (ah_d := 12) (f_edge := 6 / 5) (eta_c := 4 / 63)
        (phi_c := 4 / 1323) ht (by omega) hlo h3b hbridge h1 (by omega) (by omega) h2 (by omega)
        (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R3b_B4a)
    have cBinf (a₀ : ℕ) (h1 : 2 * a₀ ≤ r) (h2 : 9 * a₀ ≤ 4 * r)
        (h3 : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ 6 / 5)
        (h4 : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ 52 / 1015)
        (h5 : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
          ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ 2236 / 1030225) :=
      bridge_R3b_std (a₀ := a₀) (ah_n := 4) (ah_d := 9) (f_edge := 6 / 5) (eta_c := 52 / 1015)
        (phi_c := 2236 / 1030225) ht (by omega) hlo h3b hbridge h1 (by omega) (by omega) h2
        (by omega) (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R3b_Binf)
    interval_cases r
    · exact cB1 1 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact absurd rfl hne4
    · exact cB1 2 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact bridge_split_ratio_of_bucket (a₀ := 2) (ah_n := 1) (ah_d := 3) (xlo_n := 2)
        (xlo_d := 3) (xhi_n := 1) (xhi_d := 1) (f_edge := 4 / 3) (eta_c := 2 / 21)
        (phi_c := 2 / 441) (av := 37) (bv := 17) (cv := 51) (dv := 19) ht (by omega) (by omega)
        hbridge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hNv hDv hv_lt
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using bridge_cert_R3b_Br6)
    · exact cB1 3 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact bridge_split_ratio_of_bucket (a₀ := 3) (ah_n := 3) (ah_d := 8) (xlo_n := 5)
        (xlo_d := 8) (xhi_n := 1) (xhi_d := 1) (f_edge := 4 / 3) (eta_c := 1 / 14)
        (phi_c := 1 / 392) (av := 37) (bv := 17) (cv := 51) (dv := 19) ht (by omega) (by omega)
        hbridge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hNv hDv hv_lt
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using bridge_cert_R3b_Br8)
    · exact absurd rfl hne9
    · exact bridge_R3b_std (a₀ := 4) (ah_n := 5) (ah_d := 12) (f_edge := 4 / 3) (eta_c := 2 / 35)
        (phi_c := 2 / 1225) ht (by omega) hlo h3b hbridge (by omega) (by omega) (by omega)
        (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R3b_Br10_12)
    · exact bridge_split_ratio_of_bucket (a₀ := 4) (ah_n := 4) (ah_d := 11) (xlo_n := 7)
        (xlo_d := 11) (xhi_n := 1) (xhi_d := 1) (f_edge := 5 / 4) (eta_c := 3 / 35)
        (phi_c := 6 / 1225) (av := 37) (bv := 17) (cv := 51) (dv := 19) ht (by omega) (by omega)
        hbridge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hNv hDv hv_lt
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using bridge_cert_R3b_Br11)
    · exact bridge_R3b_std (a₀ := 5) (ah_n := 5) (ah_d := 12) (f_edge := 4 / 3) (eta_c := 2 / 35)
        (phi_c := 2 / 1225) ht (by omega) hlo h3b hbridge (by omega) (by omega) (by omega)
        (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (by simpa only [Nat.cast_ofNat] using bridge_cert_R3b_Br10_12)
    · exact cB3a 5 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB2b 6 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3a 6 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB2b 7 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3a 7 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB2b 8 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 8 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB4a 8 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 9 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB4a 9 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 10 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB4a 10 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 11 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 11 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB3b 12 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 12 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cB4a 12 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 13 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 13 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 14 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 14 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 15 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    · exact cBinf 15 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)

/-- Unified one-step separation comparison in the qutrit bridge bulk region (`r + 1` in bulk). -/
theorem qutrit_bridge_bulk_step {n t r : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n)
    (hr2 : 2 ≤ r) (hrt : r < 2 * t) (hbulk : 45 * (r + 1) + 52 * t ≤ 32 * n + 57) :
    0 < lloydSum 9 n t r ∧ 0 < lloydSum 9 n t (r + 1) ∧
      twoCenterRatio 9 n t (r + 1) ≤ twoCenterRatio 9 n t r := by
  have hbridge := hwin.2.1
  by_cases hR1 : 10 * r ≤ 3 * t
  · exact bridge_step_R1 ht hr2 hR1 hbridge
  · by_cases hR4 : 9 * t < 5 * r
    · have ht6 : 6 ≤ t := by omega
      have hL := qutrit_bridge_bulk_lloyd ht hbridge hbulk (by omega) le_rfl (by omega)
      have hc := bridge_ratio_R4 ht hR4 hrt hbridge
      exact ⟨hL.1, hL.2.1,
        qutrit_bridge_step_of_v (by norm_num) hL.1 hL.2.1 (hL.2.2.2 ht6) hc.1 hc.2⟩
    · by_cases hr2_eq : r = 2
      · subst hr2_eq; exact qutrit_bridge_step_discrete_r2 ht (by omega) hbridge
      · by_cases hr4_eq : r = 4
        · subst hr4_eq
          by_cases h417 : t = 4 ∧ n = 17
          · rcases h417 with ⟨rfl, rfl⟩
            exact ⟨qutrit_bridge_point_t4_n17_r4.1, qutrit_bridge_point_t4_n17_r4.2.1,
              qutrit_bridge_point_t4_n17_r4.2.2.1⟩
          · exact qutrit_bridge_step_discrete_r4 (by omega) (by omega) h417 hbridge
        · by_cases hr9_eq : r = 9
          · subst hr9_eq; exact qutrit_bridge_step_discrete_r9 (by omega) (by omega) hbridge
          · by_cases hR2 : r ≤ t
            · by_cases h6 : r = 6 ∧ t = 19
              · exact qutrit_bridge_step_discrete_r6_r8_r11 hbridge (Or.inl ⟨h6.1, Or.inr h6.2⟩)
              · by_cases h11 : r = 11 ∧ 33 ≤ t
                · exact qutrit_bridge_step_discrete_r6_r8_r11 hbridge
                    (Or.inr (Or.inr ⟨h11.1, by omega⟩))
                · exact bridge_step_R2_buckets ht (by omega) (by omega) hR2 hbridge hr4_eq hr9_eq
                    h6 h11
            · by_cases h3a : 5 * t ≤ 3 * r
              · exact bridge_step_R3a ht (by omega) h3a hbridge
              · by_cases h6 : r = 6 ∧ t = 4
                · exact qutrit_bridge_step_discrete_r6_r8_r11 hbridge (Or.inl ⟨h6.1, Or.inl h6.2⟩)
                · by_cases h8 : r = 8 ∧ t = 5
                  · exact qutrit_bridge_step_discrete_r6_r8_r11 hbridge (Or.inr (Or.inl h8))
                  · by_cases h11 : r = 11 ∧ t = 7
                    · exact qutrit_bridge_step_discrete_r6_r8_r11 hbridge
                        (Or.inr (Or.inr ⟨h11.1, Or.inl h11.2⟩))
                    · exact bridge_step_R3b_buckets ht (by omega) (by omega) (by omega) hbridge
                        hr4_eq hr9_eq h6 h8 h11

/-- **Main Qutrit Bridge Bulk Theorem**: for every `2 ≤ t`, `IsBridgeWindow t n`, and
`2 ≤ s ≤ 2 * t` in the bulk region `45 * s + 52 * t ≤ 32 * n + 57`:
1. `0 < lloydSum 9 n t s`,
2. `twoCenterRatio 9 n t s ≤ 505856 / 1168561`, and
3. `(twoBallInter 9 n t (s + 1) : ℝ) ≤ (557 / 746 : ℝ) ^ 2 * (twoBallInter 9 n t s : ℝ)`. -/
theorem qutrit_bridge_bulk_ratio {n t s : ℕ} (ht : 2 ≤ t) (hwin : IsBridgeWindow t n)
    (hs2 : 2 ≤ s) (hs2t : s ≤ 2 * t) (hbulk : 45 * s + 52 * t ≤ 32 * n + 57) :
    0 < lloydSum 9 n t s ∧
      twoCenterRatio 9 n t s ≤ 505856 / 1168561 ∧
      (twoBallInter 9 n t (s + 1) : ℝ) ≤ (557 / 746 : ℝ) ^ 2 * (twoBallInter 9 n t s : ℝ) := by
  -- Induction on `s ≥ 2` for parts 1 and 2
  have h12 : ∀ r, 2 ≤ r → r ≤ s →
      0 < lloydSum 9 n t r ∧ twoCenterRatio 9 n t r ≤ 505856 / 1168561 := by
    intro r hr2 hrs
    induction r with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (show 2 ≤ k + 1 by omega) with hk | hk
      · have hk1 : k + 1 = 2 := hk.symm
        rw [hk1]
        have hR2 := qutrit_bridge_R2_le ht hwin
        exact ⟨hR2.1, hR2.2.2.2⟩
      · have hih := ih (by omega) (by omega)
        have hstep := qutrit_bridge_bulk_step (r := k) ht hwin (by omega) (by omega) (by omega)
        exact ⟨hstep.2.1, hstep.2.2.trans hih.2⟩
  have hs_12 := h12 s hs2 le_rfl
  refine ⟨hs_12.1, hs_12.2, ?_⟩
  -- Part 3: `c(s + 1) ≤ (557 / 746)^2 * c(s)`
  rcases eq_or_lt_of_le hs2t with rfl | hst
  · rw [twoBallInter_eq_zero_of_two_mul_lt (by omega)]; simp only [Nat.cast_zero]; positivity
  · by_cases hR4 : 9 * t < 5 * s
    · have hc := bridge_ratio_R4 ht hR4 hst hwin.2.1
      have hmul := (div_le_iff₀ hc.1).mp hc.2
      have hconst : (5 / 17 : ℝ) ^ 2 ≤ (557 / 746 : ℝ) ^ 2 := by norm_num
      nlinarith [hc.1]
    · -- Since `5 * s ≤ 9 * t` and `72 * t < 17 * n`, `s + 1` is ALSO in Bulk!
      have hbulk1 : 45 * (s + 1) + 52 * t ≤ 32 * n + 57 := by
        have : 72 * t < 17 * n := hwin.2.1
        omega
      have hstep := qutrit_bridge_bulk_step ht hwin hs2 hst hbulk1
      -- `R(s + 1) ≤ R(s)` implies `c(s + 1)/c(s) ≤ (L(s + 1)/L(s))^2 ≤ (557/746)^2`.
      have hL_all : ∀ k, 1 ≤ k → k ≤ s + 1 → 0 < lloydSum 9 n t k := fun k hk1 hks ↦ by
        rcases eq_or_ne k 1 with rfl | hk1'
        · exact (qutrit_bridge_R1_le ht hwin.2.1).1
        · rcases eq_or_lt_of_le (show k ≤ s + 1 by omega) with rfl | hk_lt
          · exact hstep.2.1
          · exact (h12 k (by omega) (by omega)).1
      have hLprev : ∀ k, 1 ≤ k → k ≤ s → 0 < lloydSum 9 (n - 1) t k := fun k hk1 hks ↦ by
        obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        rw [Nat.succ_eq_add_one] at ht'
        have h1 := lloydSum_succ_s (Q := 9) (n := n) (t := t') (s := k) hk1 (by omega)
        have h2 : lloydSum 9 n (t' + 1) k =
            lloydSum 9 (n - 1) (t' + 1) k + ((9 : ℝ) - 1) * lloydSum 9 (n - 1) t' k := by
          have hn1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn1]
          exact lloydSum_succ_n hk1 (by omega)
        have hp1 : 0 < lloydSum 9 n (t' + 1) k := ht' ▸ hL_all k hk1 (by omega)
        have hp2 : 0 < lloydSum 9 n (t' + 1) (k + 1) := ht' ▸ hL_all (k + 1) (by omega) (by omega)
        rw [ht']
        linarith
      have hL_mono := (lloydSum_succ_s_le_ratio_one (Q := 9) (n := n) (t := t) (s := s)
        (by omega) (by omega) (by omega) (by omega) (by omega) hLprev).2
      have hL2_eq := qutrit_bridge_L2_eq ht hwin.2.1
      have hL2_hi := (qutrit_bridge_R2_le ht hwin).2.2.1
      have hL1_pos := (qutrit_bridge_R1_le ht hwin.2.1).1
      have hrat_eq :
          (1 - (t : ℝ) / (((n - 1 - t : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1))) /
            (1 + (((9 : ℕ) : ℝ) - 1) * ((t : ℝ) / (((n - 1 - t : ℕ) : ℝ) * (((9 : ℕ) : ℝ) - 1)))) =
          (8 * ((n : ℝ) - 1) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - 1)) := by
        have hbr : 72 * t < 17 * n := hwin.2.1
        have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
        have h4t1 : 4 * t + 1 ≤ n := by omega
        have h4t1_R : 4 * (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h4t1
        have hsub : ((n - 1 - t : ℕ) : ℝ) = (n : ℝ) - 1 - (t : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hnm1t : (0 : ℝ) < (n : ℝ) - 1 - (t : ℝ) := by linarith
        rw [hsub]; simp only [Nat.cast_ofNat]
        field_simp [hnm1.ne', hnm1t.ne']; ring
      have hL_rat : lloydSum 9 n t (s + 1) / lloydSum 9 n t s ≤ 557 / 746 := by
        rw [hrat_eq] at hL_mono
        have hL2_div : (8 * ((n : ℝ) - 1) - 9 * (t : ℝ)) / (8 * ((n : ℝ) - 1)) ≤ 557 / 746 := by
          have h1 : lloydSum 9 n t 2 / lloydSum 9 n t 1 ≤ 557 / 746 :=
            (div_le_iff₀ hL1_pos).mpr hL2_hi
          rwa [hL2_eq, mul_div_cancel_right₀ _ hL1_pos.ne'] at h1
        exact hL_mono.trans hL2_div
      have hL_sq : lloydSum 9 n t (s + 1) ^ 2 ≤ (557 / 746 : ℝ) ^ 2 * lloydSum 9 n t s ^ 2 := by
        have h1 : lloydSum 9 n t (s + 1) ≤ (557 / 746 : ℝ) * lloydSum 9 n t s :=
          (div_le_iff₀ hstep.1).mp hL_rat
        have h2 := pow_le_pow_left₀ hstep.2.1.le h1 2
        linarith [mul_pow (557 / 746 : ℝ) (lloydSum 9 n t s) 2]
      have hVpos : (0 : ℝ) < (TauCeti.hammingBallVolume 9 n t : ℝ) :=
        Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos 9 n t)
      have hR := hstep.2.2
      rw [twoCenterRatio_eq, twoCenterRatio_eq] at hR
      rw [div_le_div_iff₀ (sq_pos_of_pos hstep.2.1) (sq_pos_of_pos hstep.1)] at hR
      have hLs_pos : 0 < lloydSum 9 n t s ^ 2 := sq_pos_of_pos hstep.1
      have h1 : (twoBallInter 9 n t (s + 1) : ℝ) * lloydSum 9 n t s ^ 2 ≤
          (twoBallInter 9 n t s : ℝ) * lloydSum 9 n t (s + 1) ^ 2 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (twoBallInter 9 n t s)]

end BulkAssembly

end Papers.arxiv_2606_22538
