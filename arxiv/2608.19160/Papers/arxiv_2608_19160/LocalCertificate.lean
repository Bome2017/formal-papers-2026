module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19160.LocalCertificateCoeffs

import Papers.arxiv_2608_19160.IntervalCert

/-!
# Certified Local Taylor Evaluation and Proposition 3.1

This module completes the certified local argument on $[0, 0.022]$ near the modular fixed point:

1. **Outward-rounded scaled-interval Taylor evaluation**: builds strict call-by-value
   `ScaledInterval` enclosures of the rescaled Taylor coefficients of `sFun`, `laguerreF`, and
   `curvatureC` through degree $41$, incorporating the explicit $m \ge 7$ theta-tail padding from
   `LocalCertificateCoeffs`.
2. **Adaptive interval Horner certification**: runs `bisect1D` over $u = 45 t \in [0, 99 / 100]$ to
   verify $P_{41}^f(t) > 5$ and $P_{41}^{\mathcal{C}}(t) < -6000$ uniformly on $[0, 0.022]$.
3. **Local certificate**: combines the certified polynomial bounds with the analytic Cauchy
   remainders from `LocalCertificateCoeffs` to establish `local_certificate_laguerreF_pos`,
   `local_certificate_curvature`, and `local_certificate_main`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

/-! ### 1. Strict Call-by-Value Evaluation Helpers -/

private def forceNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | n' + 1 => k (n' + 1)

private def forceInt {α : Type*} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

private def forceIv {α : Type*} (I : ScaledInterval) (k : ScaledInterval → α) : α :=
  match I with
  | ⟨Int.ofNat a, Int.ofNat b⟩ => k ⟨Int.ofNat a, Int.ofNat b⟩
  | ⟨Int.ofNat a, Int.negSucc b⟩ => k ⟨Int.ofNat a, Int.negSucc b⟩
  | ⟨Int.negSucc a, Int.ofNat b⟩ => k ⟨Int.negSucc a, Int.ofNat b⟩
  | ⟨Int.negSucc a, Int.negSucc b⟩ => k ⟨Int.negSucc a, Int.negSucc b⟩

private def forceListIntAux {α : Type*} : List ℤ → List ℤ → (List ℤ → α) → α
  | [], acc, k => k acc.reverse
  | z :: zs, acc, k => forceInt z fun z' ↦ forceListIntAux zs (z' :: acc) k

private def forceListInt {α : Type*} (l : List ℤ) (k : List ℤ → α) : α :=
  forceListIntAux l [] k

private def forceListIvAux {α : Type*} :
    List ScaledInterval → List ScaledInterval → (List ScaledInterval → α) → α
  | [], acc, k => k acc.reverse
  | I :: Is, acc, k => forceIv I fun I' ↦ forceListIvAux Is (I' :: acc) k

private def forceListIv {α : Type*} (l : List ScaledInterval) (k : List ScaledInterval → α) : α :=
  forceListIvAux l [] k

private lemma forceNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

private lemma forceInt_eq {α : Type*} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  cases z <;> rfl

private lemma forceIv_eq {α : Type*} (I : ScaledInterval) (k : ScaledInterval → α) :
    forceIv I k = k I := by
  cases I with | mk a b => cases a <;> cases b <;> rfl

private lemma forceListIntAux_eq {α : Type*} (l acc : List ℤ) (k : List ℤ → α) :
    forceListIntAux l acc k = k (acc.reverse ++ l) := by
  induction l generalizing acc with
  | nil => simp [forceListIntAux]
  | cons z zs ih =>
    simp [forceListIntAux, forceInt_eq, ih, List.reverse_cons, List.append_assoc]

private lemma forceListInt_eq {α : Type*} (l : List ℤ) (k : List ℤ → α) :
    forceListInt l k = k l := by
  simp [forceListInt, forceListIntAux_eq]

private lemma forceListIvAux_eq {α : Type*} (l acc : List ScaledInterval)
    (k : List ScaledInterval → α) :
    forceListIvAux l acc k = k (acc.reverse ++ l) := by
  induction l generalizing acc with
  | nil => simp [forceListIvAux]
  | cons I Is ih =>
    simp [forceListIvAux, forceIv_eq, ih, List.reverse_cons, List.append_assoc]

private lemma forceListIv_eq {α : Type*} (l : List ScaledInterval)
    (k : List ScaledInterval → α) :
    forceListIv l k = k l := by
  simp [forceListIv, forceListIvAux_eq]

/-! ### 2. Computable Coefficient Lists for `taylorPolyP` -/

private def polyPStepAux : ℕ → ℤ → List ℤ → List ℤ → List ℤ
  | _, prev, [], acc => forceInt (-4 * prev) fun v ↦ (v :: acc).reverse
  | i, prev, c :: cs, acc =>
    forceInt ((5 + 4 * (i : ℤ)) * c - 4 * prev) fun v ↦
      polyPStepAux (i + 1) c cs (v :: acc)

private def polyPStep (p : List ℤ) : List ℤ :=
  polyPStepAux 0 0 p []

private def evenPolyPListAux : ℕ → List ℤ → List (List ℤ) → List (List ℤ)
  | 0, p, acc => (p :: acc).reverse
  | k + 1, p, acc =>
    forceListInt (polyPStep p) fun p1 ↦
    forceListInt (polyPStep p1) fun p2 ↦
      evenPolyPListAux k p2 (p :: acc)

private def evenPolyPList (K : ℕ) : List (List ℤ) :=
  evenPolyPListAux K [-3, 2] []

private lemma polyPStepAux_eq (i : ℕ) (prev : ℤ) (p acc : List ℤ) :
    polyPStepAux i prev p acc =
      acc.reverse ++
        (List.range (p.length + 1)).map fun j ↦
          if j = 0 then (5 + 4 * (i : ℤ)) * p.getD 0 0 - 4 * prev
          else (5 + 4 * ((i + j : ℕ) : ℤ)) * p.getD j 0 - 4 * p.getD (j - 1) 0 := by
  induction p generalizing i prev acc with
  | nil => simp [polyPStepAux, forceInt_eq]
  | cons c cs ih =>
    rw [polyPStepAux, forceInt_eq, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      cases j' with
      | zero =>
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
          List.getD_cons_zero, List.getD_cons_succ]
      | succ j'' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_succ]
        rw [show i + 1 + (j'' + 1) = i + (j'' + 2) by omega]

private lemma polyPStep_spec (n : ℕ) (p : List ℤ) (hlen : p.length = n + 2)
    (hcoeff : ∀ i, p.getD i 0 = (taylorPolyP n).coeff i) :
    (polyPStep p).length = n + 3 ∧
      ∀ i, (polyPStep p).getD i 0 = (taylorPolyP (n + 1)).coeff i := by
  have heq : polyPStep p = (List.range (n + 3)).map fun j ↦ (taylorPolyP (n + 1)).coeff j := by
    rw [polyPStep, polyPStepAux_eq, List.reverse_nil, List.nil_append, hlen]
    refine List.map_congr_left fun j _ ↦ ?_
    rw [coeff_taylorPolyP_succ]
    cases j with
    | zero =>
      rw [hcoeff 0]; simp
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_add]
      rw [hcoeff (j' + 1), hcoeff j']
  rw [heq]
  refine ⟨by simp, fun i ↦ ?_⟩
  by_cases hi : i < n + 3
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hge : n + 3 ≤ i := Nat.le_of_not_lt hi
    have hzero : (taylorPolyP (n + 1)).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_taylorPolyP_le (n + 1)) (by omega))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hge), Option.getD_none,
      hzero]

private lemma polyPCoeffs_iter_spec (n : ℕ) :
    ((polyPStep^[n]) [-3, 2]).length = n + 2 ∧
      ∀ i, ((polyPStep^[n]) [-3, 2]).getD i 0 = (taylorPolyP n).coeff i := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i ↦ ?_⟩
    cases i with
    | zero => simp [taylorPolyP_zero]
    | succ i =>
      cases i with
      | zero => simp [taylorPolyP_zero, Polynomial.coeff_X]
      | succ i =>
        have hzero : (taylorPolyP 0).coeff (i + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_taylorPolyP_le 0) (by omega))
        simpa [List.getD_cons_succ] using hzero.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact polyPStep_spec n _ ih.1 ih.2

private lemma evenPolyPListAux_eq (K m : ℕ) (acc : List (List ℤ)) :
    evenPolyPListAux K ((polyPStep^[2 * m]) [-3, 2]) acc =
      acc.reverse ++ (List.range (K + 1)).map fun j ↦ (polyPStep^[2 * (m + j)]) [-3, 2] := by
  induction K generalizing m acc with
  | zero => simp [evenPolyPListAux]
  | succ K ih =>
    rw [evenPolyPListAux, forceListInt_eq, forceListInt_eq,
      show polyPStep (polyPStep ((polyPStep^[2 * m]) [-3, 2])) =
        (polyPStep^[2 * (m + 1)]) [-3, 2] by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply'],
      ih (m + 1), List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      congr 2; omega

private lemma hornerReal_polyP (k : ℕ) (x : ℝ) :
    hornerReal (((polyPStep^[2 * k]) [-3, 2]).map fun z : ℤ ↦ (z : ℝ)) x =
      Polynomial.aeval x (taylorPolyP (2 * k)) := by
  obtain ⟨hlen, hcoeff⟩ := polyPCoeffs_iter_spec (2 * k)
  set p := (polyPStep^[2 * k]) [-3, 2]
  have hmap : p.map (fun z : ℤ ↦ (z : ℝ)) =
      (List.range (2 * k + 2)).map fun i ↦ ((taylorPolyP (2 * k)).coeff i : ℝ) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    have hi' : i < p.length := by simpa using hi1
    have hgi : p.getD i 0 = p[i]'hi' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    rw [← hgi, hcoeff i]
  have hdeg : (taylorPolyP (2 * k)).natDegree < 2 * k + 2 :=
    lt_of_le_of_lt (natDegree_taylorPolyP_le (2 * k)) (by omega)
  rw [hmap, hornerReal_map_range, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ) hdeg x]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-! ### 3. Strict Outward-Rounded Interval Arithmetic -/

private def sCoeff : ℕ := 10 ^ 24
private def sEval : ℕ := 10 ^ 6
private def degN : ℕ := 41

private def mulPosIv (S : ℕ) (qIv I : ScaledInterval) : ScaledInterval :=
  let lo := match I.lo with
    | Int.ofNat n => ScaledInterval.floorDiv (qIv.lo * Int.ofNat n) S
    | Int.negSucc n => ScaledInterval.floorDiv (qIv.hi * Int.negSucc n) S
  let hi := match I.hi with
    | Int.ofNat n => ScaledInterval.ceilDiv (qIv.hi * Int.ofNat n) S
    | Int.negSucc n => ScaledInterval.ceilDiv (qIv.lo * Int.negSucc n) S
  ⟨lo, hi⟩

private lemma mem_mulPosIv {S : ℕ} (hS : 0 < S) {qIv I : ScaledInterval} {q x : ℝ}
    (hq0 : 0 ≤ qIv.lo) (hq : qIv.mem S q) (hx : I.mem S x) :
    (mulPosIv S qIv I).mem S (q * x) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hqlo : (0 : ℝ) ≤ (qIv.lo : ℝ) / S := div_nonneg (by exact_mod_cast hq0) hS'.le
  have hq_nn : 0 ≤ q := le_trans hqlo hq.1
  have hscale (u v : ℤ) : ((u * v : ℤ) : ℝ) / S / S = ((u : ℝ) / S) * ((v : ℝ) / S) := by
    push_cast; field_simp
  rw [mulPosIv, ScaledInterval.mem_mk]
  constructor
  · cases hlo : I.lo with
    | ofNat n =>
      dsimp only
      have h1 := div_le_div_of_nonneg_right
        (ScaledInterval.floorDiv_le_div (a := qIv.lo * Int.ofNat n) hS) hS'.le
      rw [hscale] at h1
      have hxn : (0 : ℝ) ≤ ((Int.ofNat n : ℤ) : ℝ) / S :=
        div_nonneg (by change (0 : ℝ) ≤ ((n : ℤ) : ℝ); exact_mod_cast Int.natCast_nonneg n) hS'.le
      have hlo_eq : (I.lo : ℝ) / S = ((Int.ofNat n : ℤ) : ℝ) / S := by rw [hlo]
      exact h1.trans (mul_le_mul hq.1 (hlo_eq ▸ hx.1) hxn hq_nn)
    | negSucc n =>
      dsimp only
      have h1 := div_le_div_of_nonneg_right
        (ScaledInterval.floorDiv_le_div (a := qIv.hi * Int.negSucc n) hS) hS'.le
      rw [hscale] at h1
      have hxn : ((Int.negSucc n : ℤ) : ℝ) / S ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast Int.negSucc_le_zero n) hS'.le
      have hlo_eq : (I.lo : ℝ) / S = ((Int.negSucc n : ℤ) : ℝ) / S := by rw [hlo]
      exact h1.trans <| (mul_le_mul_of_nonpos_right hq.2 hxn).trans
        (mul_le_mul_of_nonneg_left (hlo_eq ▸ hx.1) hq_nn)
  · cases hhi : I.hi with
    | ofNat n =>
      dsimp only
      have h1 := div_le_div_of_nonneg_right
        (ScaledInterval.div_le_ceilDiv (a := qIv.hi * Int.ofNat n) hS) hS'.le
      rw [hscale] at h1
      have hhi_eq : (I.hi : ℝ) / S = ((Int.ofNat n : ℤ) : ℝ) / S := by rw [hhi]
      have hxn : (0 : ℝ) ≤ ((Int.ofNat n : ℤ) : ℝ) / S :=
        div_nonneg (by change (0 : ℝ) ≤ ((n : ℤ) : ℝ); exact_mod_cast Int.natCast_nonneg n) hS'.le
      exact ((mul_le_mul_of_nonneg_left (hhi_eq ▸ hx.2) hq_nn).trans
        (mul_le_mul_of_nonneg_right hq.2 hxn)).trans h1
    | negSucc n =>
      dsimp only
      have h1 := div_le_div_of_nonneg_right
        (ScaledInterval.div_le_ceilDiv (a := qIv.lo * Int.negSucc n) hS) hS'.le
      rw [hscale] at h1
      have hhi_eq : (I.hi : ℝ) / S = ((Int.negSucc n : ℤ) : ℝ) / S := by rw [hhi]
      have hxn : ((Int.negSucc n : ℤ) : ℝ) / S ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast Int.negSucc_le_zero n) hS'.le
      exact ((mul_le_mul_of_nonneg_left (hhi_eq ▸ hx.2) hq_nn).trans
        (mul_le_mul_of_nonpos_right hq.1 hxn)).trans h1

private def strictSqPos (S : ℕ) (I : ScaledInterval) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv (I.lo * I.lo) S, ScaledInterval.ceilDiv (I.hi * I.hi) S⟩

private lemma mem_strictSqPos {S : ℕ} (hS : 0 < S) {I : ScaledInterval} {x : ℝ}
    (hlo : 0 ≤ I.lo) (hx : I.mem S x) : (strictSqPos S I).mem S (x ^ 2) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hloR : (0 : ℝ) ≤ (I.lo : ℝ) / S := div_nonneg (by exact_mod_cast hlo) hS'.le
  have hx0 : 0 ≤ x := le_trans hloR hx.1
  have hscale (u : ℤ) : ((u * u : ℤ) : ℝ) / S / S = ((u : ℝ) / S) ^ 2 := by
    push_cast; field_simp
  rw [strictSqPos, ScaledInterval.mem_mk]
  exact ⟨(div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div hS) hS'.le).trans
      (by rw [hscale]; exact pow_le_pow_left₀ hloR hx.1 2),
    (pow_le_pow_left₀ hx0 hx.2 2).trans
      (by
        rw [← hscale]
        exact div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hS) hS'.le)⟩

private def strictPowPosAux (S : ℕ) : ScaledInterval → ScaledInterval → ℕ → ScaledInterval
  | _, acc, 0 => acc
  | base, acc, k + 1 =>
    forceIv (mulPosIv S base acc) fun acc' ↦ strictPowPosAux S base acc' k

private def strictPowPos (S : ℕ) (I : ScaledInterval) (k : ℕ) : ScaledInterval :=
  strictPowPosAux S I ⟨(S : ℤ), (S : ℤ)⟩ k

private lemma mem_strictPowPos {S : ℕ} (hS : 0 < S) {I : ScaledInterval} {x : ℝ}
    (hlo : 0 ≤ I.lo) (hx : I.mem S x) (k : ℕ) : (strictPowPos S I k).mem S (x ^ k) := by
  have haux : ∀ (m : ℕ) (acc : ScaledInterval) (y : ℝ),
      acc.mem S y → (strictPowPosAux S I acc m).mem S (x ^ m * y) := fun m ↦ by
    induction m with
    | zero => intro acc y hy; simpa [strictPowPosAux] using hy
    | succ m ih =>
      intro acc y hy
      rw [strictPowPosAux, forceIv_eq, pow_succ, mul_assoc]
      exact ih _ _ (mem_mulPosIv hS hlo hx hy)
  have h1 : (ScaledInterval.mk (S : ℤ) (S : ℤ)).mem S 1 := by
    rw [ScaledInterval.mem_mk, Int.cast_natCast, div_self (Nat.cast_ne_zero.mpr hS.ne')]
    exact ⟨le_rfl, le_rfl⟩
  simpa [strictPowPos] using haux k _ 1 h1

private def strictExpNegPiIv (S : ℕ) : ScaledInterval :=
  forceIv (divNat (piIv S) 8) fun d ↦
  forceIv (expUnitIv S 20 d) fun e0 ↦
  forceIv (strictSqPos S e0) fun e1 ↦
  forceIv (strictSqPos S e1) fun e2 ↦
  forceIv (strictSqPos S e2) fun e3 ↦
    ⟨ScaledInterval.floorDiv ((S : ℤ) * S) e3.hi.toNat,
     ScaledInterval.ceilDiv ((S : ℤ) * S) e3.lo.toNat⟩

private lemma mem_strictExpNegPiIv {S : ℕ} (hS : 0 < S)
    (he0_lo : (S : ℤ) ≤ (expUnitIv S 20 (divNat (piIv S) 8)).lo) :
    (strictExpNegPiIv S).mem S (Real.exp (-Real.pi)) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hSpos : (0 : ℤ) < S := Int.natCast_pos.mpr hS
  rw [strictExpNegPiIv, forceIv_eq, forceIv_eq, forceIv_eq, forceIv_eq, forceIv_eq]
  set d := divNat (piIv S) 8
  have hd_mem : d.mem S (Real.pi / 8) := mem_divNat (by decide) (mem_piIv hS)
  have hpi_lo : 0 ≤ (piIv S).lo := Int.ediv_nonneg (by positivity) (by positivity)
  have hd_lo : 0 ≤ d.lo := Int.ediv_nonneg hpi_lo (by positivity)
  have hd_hi : d.hi ≤ (S : ℤ) := by
    have hpi_hi : (piIv S).hi ≤ 8 * (S : ℤ) :=
      neg_le.mp ((Int.le_ediv_iff_mul_le (by positivity)).mpr (by
        have hS0 : (0 : ℤ) ≤ S := Int.natCast_nonneg S; push_cast; linarith))
    exact neg_le.mp ((Int.le_ediv_iff_mul_le (by positivity)).mpr (by push_cast; linarith))
  set e0 := expUnitIv S 20 d
  have he0_mem : e0.mem S (Real.exp (Real.pi / 8)) :=
    mem_expUnitIv hS (by decide) hd_lo hd_hi hd_mem
  have hsq_lo : ∀ {I : ScaledInterval}, (S : ℤ) ≤ I.lo → (S : ℤ) ≤ (strictSqPos S I).lo :=
    fun {I} hI ↦ (Int.le_ediv_iff_mul_le hSpos).mpr (mul_le_mul hI hI hSpos.le (by omega))
  set e1 := strictSqPos S e0
  set e2 := strictSqPos S e1
  set e3 := strictSqPos S e2
  have he1_lo : (S : ℤ) ≤ e1.lo := hsq_lo he0_lo
  have he2_lo : (S : ℤ) ≤ e2.lo := hsq_lo he1_lo
  have he3_lo : (S : ℤ) ≤ e3.lo := hsq_lo he2_lo
  have he3_mem : e3.mem S (Real.exp Real.pi) := by
    have h1 := mem_strictSqPos hS (le_trans hSpos.le he0_lo) he0_mem
    have h2 := mem_strictSqPos hS (le_trans hSpos.le he1_lo) h1
    have h3 := mem_strictSqPos hS (le_trans hSpos.le he2_lo) h2
    have hpi_eq : (((Real.exp (Real.pi / 8)) ^ 2) ^ 2) ^ 2 = Real.exp Real.pi := by
      simp only [← Real.exp_nat_mul]; congr 1; ring
    exact hpi_eq ▸ h3
  have he3_lo_pos : (0 : ℤ) < e3.lo := lt_of_lt_of_le hSpos he3_lo
  have he3_hi_pos : (0 : ℤ) < e3.hi :=
    lt_of_lt_of_le he3_lo_pos (Int.cast_le.mp ((div_le_div_iff_of_pos_right hS').mp
      (le_trans he3_mem.1 he3_mem.2)))
  have hloR : (0 : ℝ) < (e3.lo : ℝ) / S := div_pos (by exact_mod_cast he3_lo_pos) hS'
  have hinv (z : ℤ) (hz : 0 < z) :
      (((S : ℤ) * S : ℤ) : ℝ) / (z.toNat : ℝ) / S = ((z : ℝ) / S)⁻¹ := by
    have hzC : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz.le
    rw [hzC]; push_cast; field_simp
  rw [Real.exp_neg, ScaledInterval.mem_mk]
  exact ⟨le_trans (hinv e3.hi he3_hi_pos ▸ div_le_div_of_nonneg_right
      (ScaledInterval.floorDiv_le_div (a := (S : ℤ) * S) (by omega)) hS'.le)
      (inv_anti₀ (lt_of_lt_of_le hloR he3_mem.1) he3_mem.2),
    le_trans (inv_anti₀ hloR he3_mem.1) (hinv e3.lo he3_lo_pos ▸ div_le_div_of_nonneg_right
      (ScaledInterval.div_le_ceilDiv (a := (S : ℤ) * S) (by omega)) hS'.le)⟩

private def hornerIntPosAux (S : ℕ) (qIv : ScaledInterval) :
    List ℤ → ScaledInterval → ScaledInterval
  | [], acc => acc
  | c :: cs, acc =>
    forceIv ((ScaledInterval.ofInt S c).add (mulPosIv S qIv acc)) fun acc' ↦
      hornerIntPosAux S qIv cs acc'

private def hornerIntPos (S : ℕ) (qIv : ScaledInterval) (p : List ℤ) : ScaledInterval :=
  match p.reverse with
  | [] => ⟨0, 0⟩
  | c :: cs => hornerIntPosAux S qIv cs (ScaledInterval.ofInt S c)

private def hornerPosAux (S : ℕ) (xIv : ScaledInterval) :
    List ScaledInterval → ScaledInterval → ScaledInterval
  | [], acc => acc
  | c :: cs, acc =>
    forceIv (c.add (mulPosIv S xIv acc)) fun acc' ↦
      hornerPosAux S xIv cs acc'

private def hornerPos (S : ℕ) (cs : List ScaledInterval) (xIv : ScaledInterval) :
    ScaledInterval :=
  match cs.reverse with
  | [] => ⟨0, 0⟩
  | c :: cs' => hornerPosAux S xIv cs' c

private lemma mem_hornerPosAux {S : ℕ} (hS : 0 < S) {xIv : ScaledInterval} {x : ℝ}
    (hx0 : 0 ≤ xIv.lo) (hx : xIv.mem S x) :
    ∀ {cs : List ScaledInterval} {rs : List ℝ} {accIv : ScaledInterval} {acc : ℝ},
      List.Forall₂ (ScaledInterval.mem S) cs rs → accIv.mem S acc →
      (hornerPosAux S xIv cs accIv).mem S (hornerReal rs.reverse x + acc * x ^ rs.length)
  | [], [], accIv, acc, .nil, hacc => by simpa [hornerPosAux] using hacc
  | c :: cs, r :: rs, accIv, acc, .cons hc htail, hacc => by
    rw [hornerPosAux, forceIv_eq, List.reverse_cons, hornerReal_append_singleton,
      List.length_reverse, List.length_cons]
    have hstep := mem_hornerPosAux hS hx0 hx htail
      (ScaledInterval.mem_add hc (mem_mulPosIv hS hx0 hx hacc))
    have halg : hornerReal rs.reverse x + (r + x * acc) * x ^ rs.length =
        hornerReal rs.reverse x + r * x ^ rs.length + acc * x ^ (rs.length + 1) := by
      rw [pow_succ']; ring
    exact halg ▸ hstep

private lemma mem_hornerPos {S : ℕ} (hS : 0 < S) {cs : List ScaledInterval} {rs : List ℝ}
    {xIv : ScaledInterval} {x : ℝ} (hx0 : 0 ≤ xIv.lo)
    (hcs : List.Forall₂ (ScaledInterval.mem S) cs rs) (hx : xIv.mem S x) :
    (hornerPos S cs xIv).mem S (hornerReal rs x) := by
  have hrev : List.Forall₂ (ScaledInterval.mem S) cs.reverse rs.reverse :=
    List.forall₂_reverse_iff.mpr hcs
  rw [hornerPos]
  generalize hcs_rev : cs.reverse = csR at hrev ⊢
  generalize hrs_rev : rs.reverse = rsR at hrev
  cases hrev with
  | nil =>
    have hrs : rs = [] := List.reverse_eq_nil_iff.mp hrs_rev
    subst hrs; simp [ScaledInterval.mem_mk]
  | @cons c r cs' rs' hc htail =>
    have hmain := mem_hornerPosAux hS hx0 hx htail hc
    have hrs : rs = rs'.reverse ++ [r] := by
      have := congrArg List.reverse hrs_rev
      simpa [List.reverse_cons] using this
    rw [hrs, hornerReal_append_singleton, List.length_reverse]
    exact hmain

private lemma hornerIntPosAux_eq (S : ℕ) (qIv : ScaledInterval) (cs : List ℤ)
    (acc : ScaledInterval) :
    hornerIntPosAux S qIv cs acc = hornerPosAux S qIv (cs.map (ScaledInterval.ofInt S)) acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih => simp [hornerIntPosAux, hornerPosAux, forceIv_eq, ih]

private lemma mem_hornerIntPos {S : ℕ} (hS : 0 < S) {qIv : ScaledInterval} {q : ℝ}
    (hq0 : 0 ≤ qIv.lo) (hq : qIv.mem S q) (p : List ℤ) :
    (hornerIntPos S qIv p).mem S (hornerReal (p.map fun z : ℤ ↦ (z : ℝ)) q) := by
  have heq : hornerIntPos S qIv p = hornerPos S (p.map (ScaledInterval.ofInt S)) qIv := by
    rw [hornerIntPos, hornerPos, ← List.map_reverse]
    cases p.reverse with
    | nil => rfl
    | cons c cs => simp [hornerIntPosAux_eq]
  rw [heq]
  refine mem_hornerPos hS hq0 ?_ hq
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun z _ ↦ ScaledInterval.mem_ofInt hS z

/-! ### 4. Certificate Coefficient Construction and Soundness -/

private def foldMTerms (p : List ℤ) (denBase : ℕ) :
    List (ScaledInterval × ScaledInterval × ℕ) → ScaledInterval → ScaledInterval
  | [], acc => acc
  | ⟨qIv, eIv, pow100⟩ :: rest, acc =>
    forceIv (hornerIntPos sCoeff qIv p) fun v1 ↦
    forceIv (mulPosIv sCoeff qIv v1) fun v2 ↦
    forceIv (mulPosIv sCoeff eIv v2) fun v3 ↦
    forceIv (acc.add (divNat v3 (denBase * pow100))) fun acc' ↦
      foldMTerms p denBase rest acc'

private def aIvListAux (mdata : List (ScaledInterval × ScaledInterval × ℕ)) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℤ) → List ScaledInterval → List ScaledInterval
  | _, _, _, _, _, [], acc => acc.reverse
  | k, fact2k, pow45, pow4, pow5, p :: ps, acc =>
    forceInt (ScaledInterval.ceilDiv ((10 ^ 6 : ℤ) * (pow4 : ℤ)) pow5) fun pad ↦
    forceNat (fact2k * pow45) fun denBase ↦
    forceIv (foldMTerms p denBase mdata ⟨-pad, pad⟩) fun tot ↦
    forceNat (fact2k * (2 * k + 1) * (2 * k + 2)) fun factNext ↦
    forceNat (pow45 * 45) fun pow45Next ↦
    forceNat (pow4 * 4) fun pow4Next ↦
    forceNat (pow5 * 5) fun pow5Next ↦
      aIvListAux mdata (k + 1) factNext pow45Next pow4Next pow5Next ps (tot :: acc)

private def listGetD : List ScaledInterval → ℕ → ScaledInterval
  | [], _ => ⟨0, 0⟩
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n

private lemma listGetD_eq_getD (l : List ScaledInterval) (n : ℕ) :
    listGetD l n = l.getD n ⟨0, 0⟩ := by
  induction l generalizing n with
  | nil => simp [listGetD]
  | cons x xs ih =>
    cases n with
    | zero => simp [listGetD]
    | succ n => simp [listGetD, ih]

private def convStepFAux (a : List ScaledInterval) (n : ℕ) :
    ℕ → ScaledInterval → ScaledInterval
  | 0, acc => acc
  | rem + 1, acc =>
    let i := n - rem
    let j := rem
    let t1 := mulNat ((listGetD a (i + 1)).mul sCoeff (listGetD a (j + 1)))
      ((i + 1) * (j + 1))
    let t2 := mulNat ((listGetD a i).mul sCoeff (listGetD a (j + 2)))
      ((j + 1) * (j + 2))
    forceIv (acc.add (t1.sub t2)) fun acc' ↦
      convStepFAux a n rem acc'

private def convStepCAux (f : List ScaledInterval) (n : ℕ) :
    ℕ → ScaledInterval → ScaledInterval
  | 0, acc => acc
  | rem + 1, acc =>
    let i := n - rem
    let j := rem
    let t1 := mulNat ((listGetD f i).mul sCoeff (listGetD f (j + 2)))
      ((j + 1) * (j + 2))
    let t2 := mulNat ((listGetD f (i + 1)).mul sCoeff (listGetD f (j + 1)))
      ((i + 1) * (j + 1))
    forceIv (acc.add (t1.sub t2)) fun acc' ↦
      convStepCAux f n rem acc'

private def rescaleIv (mulF : ℕ) (I : ScaledInterval) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv (I.lo * (mulF : ℤ) * (sEval : ℤ)) sCoeff,
   ScaledInterval.ceilDiv (I.hi * (mulF : ℤ) * (sEval : ℤ)) sCoeff⟩

private lemma mem_rescaleIv (mulF : ℕ) {I : ScaledInterval} {x : ℝ} (hx : I.mem sCoeff x) :
    (rescaleIv mulF I).mem sEval ((mulF : ℝ) * x) := by
  have hSc : (0 : ℕ) < sCoeff := by decide
  have hSe : (0 : ℕ) < sEval := by decide
  have hSc' : (0 : ℝ) < sCoeff := Nat.cast_pos.mpr hSc
  have hSe' : (0 : ℝ) < sEval := Nat.cast_pos.mpr hSe
  have hscale (z : ℤ) :
      (((z * (mulF : ℤ) * (sEval : ℤ) : ℤ) : ℝ) / sCoeff) / sEval =
        (mulF : ℝ) * ((z : ℝ) / sCoeff) := by
    push_cast; field_simp [hSc'.ne', hSe'.ne']
  rw [rescaleIv, ScaledInterval.mem_mk]
  exact ⟨(div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div hSc) hSe'.le).trans
      (hscale I.lo ▸ mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg mulF)),
    (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg mulF)).trans
      (hscale I.hi ▸ div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hSc) hSe'.le)⟩

private def buildCertLists : List ScaledInterval × List ScaledInterval :=
  forceIv (piIv sCoeff) fun piC ↦
  forceIv (mulNat (strictExpNegPiIv sCoeff) 100) fun eC ↦
  forceIv (mulNat piC 4) fun q2 ↦
  forceIv (mulNat piC 9) fun q3 ↦
  forceIv (mulNat piC 16) fun q4 ↦
  forceIv (mulNat piC 25) fun q5 ↦
  forceIv (mulNat piC 36) fun q6 ↦
  forceIv (strictPowPos sCoeff eC 4) fun e2 ↦
  forceIv (strictPowPos sCoeff eC 9) fun e3 ↦
  forceIv (strictPowPos sCoeff eC 16) fun e4 ↦
  forceIv (strictPowPos sCoeff eC 25) fun e5 ↦
  forceIv (strictPowPos sCoeff eC 36) fun e6 ↦
  let mdata := [(piC, eC, 100 ^ 1), (q2, e2, 100 ^ 4), (q3, e3, 100 ^ 9),
    (q4, e4, 100 ^ 16), (q5, e5, 100 ^ 25), (q6, e6, 100 ^ 36)]
  let aList := aIvListAux mdata 0 1 1 1 1 (evenPolyPList (degN + 4)) []
  forceListIv aList fun aList' ↦
  let fList := (List.range (degN + 3)).map fun n ↦ convStepFAux aList' n (n + 1) ⟨0, 0⟩
  forceListIv fList fun fList' ↦
  let fSmall := (List.range (degN + 1)).map fun n ↦
    rescaleIv (45 ^ 2) (listGetD fList' n)
  let cSmall := (List.range (degN + 1)).map fun n ↦
    rescaleIv (45 ^ 6) (convStepCAux fList' n (n + 1) ⟨0, 0⟩)
  forceListIv fSmall fun fSmall' ↦
  forceListIv cSmall fun cSmall' ↦
  (fSmall', cSmall')

private lemma mem_foldMTerms (k : ℕ)
    (mdata : List (ScaledInterval × ScaledInterval × ℕ)) (ms : List ℕ)
    (hdata : List.Forall₂ (fun d m ↦
      0 ≤ d.1.lo ∧ d.1.mem sCoeff (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) ∧
      0 ≤ d.2.1.lo ∧ d.2.1.mem sCoeff ((100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2)) ∧
      d.2.2 = 100 ^ ((m + 1) ^ 2)) mdata ms)
    (accIv : ScaledInterval) (acc : ℝ) (hacc : accIv.mem sCoeff acc) :
    (foldMTerms ((polyPStep^[2 * k]) [-3, 2]) ((2 * k).factorial * 45 ^ k) mdata accIv).mem
      sCoeff
      (acc + (ms.map fun m ↦
        let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
        q * (100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2) *
          Polynomial.aeval q (taylorPolyP (2 * k)) /
            (((2 * k).factorial * 45 ^ k * 100 ^ ((m + 1) ^ 2) : ℕ) : ℝ)).sum) := by
  have hSc : (0 : ℕ) < sCoeff := by decide
  induction hdata generalizing accIv acc with
  | nil => simpa [foldMTerms] using hacc
  | @cons d m rest ms' hd htail ih =>
    rcases d with ⟨qIv, eIv, pow100⟩
    rcases hd with ⟨hq0, hq, he0, he, hpow⟩
    subst hpow
    rw [foldMTerms, forceIv_eq, forceIv_eq, forceIv_eq, forceIv_eq]
    have hv1 := hornerReal_polyP k (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) ▸
      mem_hornerIntPos hSc hq0 hq ((polyPStep^[2 * k]) [-3, 2])
    have hv2 := mem_mulPosIv hSc hq0 hq hv1
    have hv3 := mem_mulPosIv hSc he0 he hv2
    have hden : 0 < (2 * k).factorial * 45 ^ k * 100 ^ ((m + 1) ^ 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (by positivity)) (by positivity)
    have hv4 := mem_divNat hden hv3
    have hcomm :
        (100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2) *
          (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 *
            Polynomial.aeval (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) (taylorPolyP (2 * k))) /
            (((2 * k).factorial * 45 ^ k * 100 ^ ((m + 1) ^ 2) : ℕ) : ℝ) =
        Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2) *
          Polynomial.aeval (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) (taylorPolyP (2 * k)) /
            (((2 * k).factorial * 45 ^ k * 100 ^ ((m + 1) ^ 2) : ℕ) : ℝ) := by ring
    have hnext := ScaledInterval.mem_add hacc (hcomm ▸ hv4)
    have hres := ih _ _ hnext
    simpa [List.map_cons, List.sum_cons, add_assoc] using hres

private lemma mem_fold_scaledA (k : ℕ)
    (mdata : List (ScaledInterval × ScaledInterval × ℕ))
    (hdata : List.Forall₂ (fun d m ↦
      0 ≤ d.1.lo ∧ d.1.mem sCoeff (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) ∧
      0 ≤ d.2.1.lo ∧ d.2.1.mem sCoeff ((100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2)) ∧
      d.2.2 = 100 ^ ((m + 1) ^ 2)) mdata [0, 1, 2, 3, 4, 5]) :
    (foldMTerms ((polyPStep^[2 * k]) [-3, 2]) ((2 * k).factorial * 45 ^ k) mdata
      ⟨-(ScaledInterval.ceilDiv ((10 ^ 6 : ℤ) * ((4 ^ k : ℕ) : ℤ)) (5 ^ k)),
        ScaledInterval.ceilDiv ((10 ^ 6 : ℤ) * ((4 ^ k : ℕ) : ℤ)) (5 ^ k)⟩).mem
      sCoeff (scaledA k) := by
  have hSc : (0 : ℕ) < sCoeff := by decide
  have hSc' : (0 : ℝ) < sCoeff := Nat.cast_pos.mpr hSc
  have hceil : (1 / (10 : ℝ) ^ 18) * (4 / 5 : ℝ) ^ k ≤
      (ScaledInterval.ceilDiv ((10 ^ 6 : ℤ) * ((4 ^ k : ℕ) : ℤ)) (5 ^ k) : ℝ) / sCoeff := by
    have h1 := div_le_div_of_nonneg_right
      (ScaledInterval.div_le_ceilDiv (a := (10 ^ 6 : ℤ) * ((4 ^ k : ℕ) : ℤ))
        (by positivity : 0 < 5 ^ k)) hSc'.le
    have h2 : (((10 ^ 6 : ℤ) * ((4 ^ k : ℕ) : ℤ) : ℤ) : ℝ) / ((5 ^ k : ℕ) : ℝ) / sCoeff =
        (1 / (10 : ℝ) ^ 18) * (4 / 5 : ℝ) ^ k := by
      dsimp [sCoeff]; push_cast; rw [div_pow]; field_simp; ring
    exact h2 ▸ h1
  have hpad :
      (ScaledInterval.mk (-(ScaledInterval.ceilDiv ((10 ^ 6 : ℤ) * ((4 ^ k : ℕ) : ℤ)) (5 ^ k)))
        (ScaledInterval.ceilDiv ((10 ^ 6 : ℤ) * ((4 ^ k : ℕ) : ℤ)) (5 ^ k))).mem sCoeff
        (scaledA k - ∑ m ∈ Finset.range 6,
          let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
          q * (100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2) *
            Polynomial.aeval q (taylorPolyP (2 * k)) /
              (((2 * k).factorial * 45 ^ k * 100 ^ ((m + 1) ^ 2) : ℕ) : ℝ)) := by
    rw [ScaledInterval.mem_mk, Int.cast_neg, neg_div]
    exact abs_le.mp ((abs_scaledA_sub_partial_le k).trans hceil)
  have hfold := mem_foldMTerms k mdata [0, 1, 2, 3, 4, 5] hdata _ _ hpad
  have hsum6 : ([0, 1, 2, 3, 4, 5].map fun m : ℕ ↦
      let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
      q * (100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2) *
        Polynomial.aeval q (taylorPolyP (2 * k)) /
          (((2 * k).factorial * 45 ^ k * 100 ^ ((m + 1) ^ 2) : ℕ) : ℝ)).sum =
      ∑ m ∈ Finset.range 6,
        let q := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
        q * (100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2) *
          Polynomial.aeval q (taylorPolyP (2 * k)) /
            (((2 * k).factorial * 45 ^ k * 100 ^ ((m + 1) ^ 2) : ℕ) : ℝ) := by
    simp [Finset.sum_range_succ]; ring
  rwa [hsum6, sub_add_cancel] at hfold

private lemma forall₂_append_singleton {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} {a : α} {b : β}
    (h : List.Forall₂ R l₁ l₂) (hab : R a b) : List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h1 _ ih => exact .cons h1 ih

private lemma mem_aIvListAux_spec (mdata : List (ScaledInterval × ScaledInterval × ℕ))
    (hdata : List.Forall₂ (fun d m ↦
      0 ≤ d.1.lo ∧ d.1.mem sCoeff (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) ∧
      0 ≤ d.2.1.lo ∧ d.2.1.mem sCoeff ((100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2)) ∧
      d.2.2 = 100 ^ ((m + 1) ^ 2)) mdata [0, 1, 2, 3, 4, 5])
    (K : ℕ) :
    ∀ k (acc : List ScaledInterval),
      List.Forall₂ (ScaledInterval.mem sCoeff) acc.reverse ((List.range k).map scaledA) →
      List.Forall₂ (ScaledInterval.mem sCoeff)
        (aIvListAux mdata k (2 * k).factorial (45 ^ k) (4 ^ k) (5 ^ k)
          ((List.range (K + 1)).map fun j ↦ (polyPStep^[2 * (k + j)]) [-3, 2]) acc)
        ((List.range (k + K + 1)).map scaledA) := by
  induction K with
  | zero =>
    intro k acc hacc
    rw [show List.range (0 + 1) = [0] from rfl, List.map_singleton, Nat.add_zero,
      aIvListAux, forceInt_eq, forceNat_eq, forceIv_eq, forceNat_eq, forceNat_eq, forceNat_eq,
      forceNat_eq, aIvListAux, List.reverse_cons, List.range_succ, List.map_append,
      List.map_singleton]
    exact forall₂_append_singleton hacc (mem_fold_scaledA k mdata hdata)
  | succ K ih =>
    intro k acc hacc
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, aIvListAux,
      forceInt_eq, forceNat_eq, forceIv_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq]
    have hfact : (2 * k).factorial * (2 * k + 1) * (2 * k + 2) = (2 * (k + 1)).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hmap : List.map ((fun j ↦ (polyPStep^[2 * (k + j)]) [-3, 2]) ∘ Nat.succ)
        (List.range (K + 1)) =
        (List.range (K + 1)).map fun j ↦ (polyPStep^[2 * (k + 1 + j)]) [-3, 2] :=
      List.map_congr_left fun j _ ↦ by simp only [Function.comp_apply]; congr 2; omega
    have hacc' : List.Forall₂ (ScaledInterval.mem sCoeff)
        ((foldMTerms ((polyPStep^[2 * k]) [-3, 2]) ((2 * k).factorial * 45 ^ k) mdata
          ⟨-(ScaledInterval.ceilDiv ((10 ^ 6 : ℤ) * ((4 ^ k : ℕ) : ℤ)) (5 ^ k)),
            ScaledInterval.ceilDiv ((10 ^ 6 : ℤ) * ((4 ^ k : ℕ) : ℤ)) (5 ^ k)⟩) :: acc).reverse
        ((List.range (k + 1)).map scaledA) := by
      rw [List.reverse_cons, List.range_succ, List.map_append, List.map_singleton]
      exact forall₂_append_singleton hacc (mem_fold_scaledA k mdata hdata)
    have hrec := ih (k + 1) _ hacc'
    rw [show k + 1 + K + 1 = k + (K + 1) + 1 by omega] at hrec
    simpa only [Nat.add_zero, hfact, pow_succ, hmap] using hrec

private lemma mem_convStepFAux {aList : List ScaledInterval} {n : ℕ}
    (ha : ∀ i ≤ n + 2, (listGetD aList i).mem sCoeff (scaledA i)) :
    (convStepFAux aList n (n + 1) ⟨0, 0⟩).mem sCoeff (scaledF n) := by
  have hSc : (0 : ℕ) < sCoeff := by decide
  have haux : ∀ rem (hrem : rem ≤ n + 1) (accIv : ScaledInterval) (acc : ℝ),
      accIv.mem sCoeff acc →
      (convStepFAux aList n rem accIv).mem sCoeff
        (acc + ∑ k ∈ Finset.range rem,
          ((((n - k + 1) * (k + 1) : ℕ) : ℝ) * (scaledA (n - k + 1) * scaledA (k + 1)) -
           (((k + 1) * (k + 2) : ℕ) : ℝ) * (scaledA (n - k) * scaledA (k + 2)))) := fun rem ↦ by
    induction rem with
    | zero => intro _ _ _ hacc; simpa [convStepFAux] using hacc
    | succ rem ih =>
      intro hrem accIv acc hacc
      rw [convStepFAux, forceIv_eq]
      have ht1 := mem_mulNat ((n - rem + 1) * (rem + 1))
        (ScaledInterval.mem_mul hSc (ha (n - rem + 1) (by omega)) (ha (rem + 1) (by omega)))
      have ht2 := mem_mulNat ((rem + 1) * (rem + 2))
        (ScaledInterval.mem_mul hSc (ha (n - rem) (by omega)) (ha (rem + 2) (by omega)))
      have hnext := ScaledInterval.mem_add hacc (ScaledInterval.mem_sub ht1 ht2)
      have hres := ih (by omega) _ _ hnext
      rw [Finset.sum_range_succ]
      convert hres using 1
      ring
  have h0 : (ScaledInterval.mk 0 0).mem sCoeff 0 := by simp [ScaledInterval.mem_mk]
  have hmain := haux (n + 1) le_rfl ⟨0, 0⟩ 0 h0
  rw [zero_add] at hmain
  rw [scaledF_eq_sum]
  have hrev :
      (∑ k ∈ Finset.range (n + 1),
        ((((n - k + 1) * (k + 1) : ℕ) : ℝ) * (scaledA (n - k + 1) * scaledA (k + 1)) -
         (((k + 1) * (k + 2) : ℕ) : ℝ) * (scaledA (n - k) * scaledA (k + 2)))) =
      ∑ i ∈ Finset.range (n + 1),
        ((((i + 1) * (n - i + 1) : ℕ) : ℝ) * (scaledA (i + 1) * scaledA (n - i + 1)) -
         (((n - i + 1) * (n - i + 2) : ℕ) : ℝ) * (scaledA i * scaledA (n - i + 2))) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
  exact hrev ▸ hmain

private lemma mem_convStepCAux {fList : List ScaledInterval} {n : ℕ}
    (hf : ∀ i ≤ n + 2, (listGetD fList i).mem sCoeff (scaledF i)) :
    (convStepCAux fList n (n + 1) ⟨0, 0⟩).mem sCoeff (scaledC n) := by
  have hSc : (0 : ℕ) < sCoeff := by decide
  have haux : ∀ rem (hrem : rem ≤ n + 1) (accIv : ScaledInterval) (acc : ℝ),
      accIv.mem sCoeff acc →
      (convStepCAux fList n rem accIv).mem sCoeff
        (acc + ∑ k ∈ Finset.range rem,
          ((((k + 1) * (k + 2) : ℕ) : ℝ) * (scaledF (n - k) * scaledF (k + 2)) -
           (((n - k + 1) * (k + 1) : ℕ) : ℝ) * (scaledF (n - k + 1) * scaledF (k + 1)))) :=
    fun rem ↦ by
    induction rem with
    | zero => intro _ _ _ hacc; simpa [convStepCAux] using hacc
    | succ rem ih =>
      intro hrem accIv acc hacc
      rw [convStepCAux, forceIv_eq]
      have ht1 := mem_mulNat ((rem + 1) * (rem + 2))
        (ScaledInterval.mem_mul hSc (hf (n - rem) (by omega)) (hf (rem + 2) (by omega)))
      have ht2 := mem_mulNat ((n - rem + 1) * (rem + 1))
        (ScaledInterval.mem_mul hSc (hf (n - rem + 1) (by omega)) (hf (rem + 1) (by omega)))
      have hnext := ScaledInterval.mem_add hacc (ScaledInterval.mem_sub ht1 ht2)
      have hres := ih (by omega) _ _ hnext
      rw [Finset.sum_range_succ]
      convert hres using 1
      ring
  have h0 : (ScaledInterval.mk 0 0).mem sCoeff 0 := by simp [ScaledInterval.mem_mk]
  have hmain := haux (n + 1) le_rfl ⟨0, 0⟩ 0 h0
  rw [zero_add] at hmain
  rw [scaledC_eq_sum]
  have hrev :
      (∑ k ∈ Finset.range (n + 1),
        ((((k + 1) * (k + 2) : ℕ) : ℝ) * (scaledF (n - k) * scaledF (k + 2)) -
         (((n - k + 1) * (k + 1) : ℕ) : ℝ) * (scaledF (n - k + 1) * scaledF (k + 1)))) =
      ∑ i ∈ Finset.range (n + 1),
        ((((n - i + 1) * (n - i + 2) : ℕ) : ℝ) * (scaledF i * scaledF (n - i + 2)) -
         (((i + 1) * (n - i + 1) : ℕ) : ℝ) * (scaledF (i + 1) * scaledF (n - i + 1))) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
  exact hrev ▸ hmain

private lemma mem_buildCertLists :
    List.Forall₂ (ScaledInterval.mem sEval) buildCertLists.1
        ((List.range 42).map fun n ↦ (45 : ℝ) ^ 2 * scaledF n) ∧
    List.Forall₂ (ScaledInterval.mem sEval) buildCertLists.2
        ((List.range 42).map fun n ↦ (45 : ℝ) ^ 6 * scaledC n) := by
  have hSc : (0 : ℕ) < sCoeff := by decide
  rw [buildCertLists]
  simp only [forceIv_eq, forceListIv_eq]
  set piC := piIv sCoeff
  set eC := mulNat (strictExpNegPiIv sCoeff) 100
  have hpi_mem : piC.mem sCoeff Real.pi := mem_piIv hSc
  have hpi_lo : 0 ≤ piC.lo := Int.ediv_nonneg (by positivity) (by positivity)
  have heC_mem : eC.mem sCoeff (100 * Real.exp (-Real.pi)) := by
    simpa [mul_comm] using mem_mulNat 100 (mem_strictExpNegPiIv hSc (by decide))
  have heC_lo : 0 ≤ eC.lo := by
    have h0 : 0 ≤ (strictExpNegPiIv sCoeff).lo := by decide
    exact mul_nonneg h0 (by positivity)
  have hqm : ∀ m : ℕ, 0 ≤ (mulNat piC ((m + 1) ^ 2)).lo ∧
      (mulNat piC ((m + 1) ^ 2)).mem sCoeff (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) := fun m ↦
    ⟨mul_nonneg hpi_lo (by positivity), by
      have hm := mem_mulNat ((m + 1) ^ 2) hpi_mem
      rwa [Nat.cast_pow] at hm⟩
  have hem : ∀ m : ℕ, 0 ≤ (strictPowPos sCoeff eC ((m + 1) ^ 2)).lo ∧
      (strictPowPos sCoeff eC ((m + 1) ^ 2)).mem sCoeff
        ((100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2)) := fun m ↦ by
    have hmem := mem_strictPowPos hSc heC_lo heC_mem ((m + 1) ^ 2)
    have hlo_aux : ∀ (r : ℕ) (acc : ScaledInterval), 0 ≤ acc.lo →
        0 ≤ (strictPowPosAux sCoeff eC acc r).lo := fun r ↦ by
      induction r with
      | zero => intro acc ha; exact ha
      | succ r ih =>
        intro acc ha
        rw [strictPowPosAux, forceIv_eq]
        refine ih _ ?_
        cases hacc : acc.lo with
        | ofNat n =>
          have h1 : (mulPosIv sCoeff eC acc).lo =
              ScaledInterval.floorDiv (eC.lo * Int.ofNat n) sCoeff := by
            rw [mulPosIv]; dsimp only; rw [hacc]
          rw [h1]
          exact Int.ediv_nonneg (mul_nonneg heC_lo (Int.natCast_nonneg n)) (by positivity)
        | negSucc n => omega
    exact ⟨hlo_aux _ _ (Int.natCast_nonneg sCoeff), hmem⟩
  have hmdata : List.Forall₂ (fun d m ↦
      0 ≤ d.1.lo ∧ d.1.mem sCoeff (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2) ∧
      0 ≤ d.2.1.lo ∧ d.2.1.mem sCoeff ((100 * Real.exp (-Real.pi)) ^ ((m + 1) ^ 2)) ∧
      d.2.2 = 100 ^ ((m + 1) ^ 2))
      [(piC, eC, 100 ^ 1), (mulNat piC 4, strictPowPos sCoeff eC 4, 100 ^ 4),
       (mulNat piC 9, strictPowPos sCoeff eC 9, 100 ^ 9),
       (mulNat piC 16, strictPowPos sCoeff eC 16, 100 ^ 16),
       (mulNat piC 25, strictPowPos sCoeff eC 25, 100 ^ 25),
       (mulNat piC 36, strictPowPos sCoeff eC 36, 100 ^ 36)]
      [0, 1, 2, 3, 4, 5] := by
    refine List.Forall₂.cons
      ⟨hpi_lo, by simpa using hpi_mem, heC_lo, by simpa using heC_mem, rfl⟩ ?_
    refine List.Forall₂.cons ⟨(hqm 1).1, (hqm 1).2, (hem 1).1, (hem 1).2, rfl⟩ ?_
    refine List.Forall₂.cons ⟨(hqm 2).1, (hqm 2).2, (hem 2).1, (hem 2).2, rfl⟩ ?_
    refine List.Forall₂.cons ⟨(hqm 3).1, (hqm 3).2, (hem 3).1, (hem 3).2, rfl⟩ ?_
    refine List.Forall₂.cons ⟨(hqm 4).1, (hqm 4).2, (hem 4).1, (hem 4).2, rfl⟩ ?_
    exact List.Forall₂.cons ⟨(hqm 5).1, (hqm 5).2, (hem 5).1, (hem 5).2, rfl⟩ List.Forall₂.nil
  have heven : evenPolyPList (degN + 4) =
      (List.range (degN + 4 + 1)).map fun j ↦ (polyPStep^[2 * (0 + j)]) [-3, 2] := by
    simpa [evenPolyPList] using evenPolyPListAux_eq (degN + 4) 0 []
  set mdata := [(piC, eC, 100 ^ 1), (mulNat piC 4, strictPowPos sCoeff eC 4, 100 ^ 4),
    (mulNat piC 9, strictPowPos sCoeff eC 9, 100 ^ 9),
    (mulNat piC 16, strictPowPos sCoeff eC 16, 100 ^ 16),
    (mulNat piC 25, strictPowPos sCoeff eC 25, 100 ^ 25),
    (mulNat piC 36, strictPowPos sCoeff eC 36, 100 ^ 36)]
  set aList := aIvListAux mdata 0 1 1 1 1 (evenPolyPList (degN + 4)) []
  have ha_all : List.Forall₂ (ScaledInterval.mem sCoeff) aList
      ((List.range (degN + 5)).map scaledA) := by
    have h0 := mem_aIvListAux_spec mdata hmdata (degN + 4) 0 [] List.Forall₂.nil
    have hadd : 0 + (degN + 4) + 1 = degN + 5 := by omega
    have hfac : Nat.factorial (2 * 0) = 1 := rfl
    rw [hadd, hfac, Nat.pow_zero 45, Nat.pow_zero 4, Nat.pow_zero 5, ← heven] at h0
    exact h0
  have ha_get : ∀ i ≤ degN + 4, (listGetD aList i).mem sCoeff (scaledA i) := fun i hi ↦ by
    rw [listGetD_eq_getD]
    have hlen : aList.length = degN + 5 := ha_all.length_eq.trans (by simp)
    have hlt : i < aList.length := by omega
    have hlt2 : i < ((List.range (degN + 5)).map scaledA).length := by simp; omega
    have h := (List.forall₂_iff_get.mp ha_all).2 i hlt hlt2
    simpa [List.getD_eq_getElem?_getD, hlt] using h
  set fList := (List.range (degN + 3)).map fun n ↦ convStepFAux aList n (n + 1) ⟨0, 0⟩
  have hf_get : ∀ i ≤ degN + 2, (listGetD fList i).mem sCoeff (scaledF i) := fun i hi ↦ by
    rw [listGetD_eq_getD]
    have hlt : i < fList.length := by simp [fList]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simpa [fList] using mem_convStepFAux (n := i) fun j hj ↦ ha_get j (by omega)
  have hdeg : degN + 1 = 42 := rfl
  constructor
  · rw [hdeg, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro n hn
    have hlt : n < 42 := List.mem_range.mp hn
    have h := mem_rescaleIv (45 ^ 2) (hf_get n (by dsimp [degN]; omega))
    rwa [Nat.cast_pow] at h
  · rw [hdeg, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro n hn
    have hlt : n < 42 := List.mem_range.mp hn
    have h := mem_rescaleIv (45 ^ 6)
      (mem_convStepCAux (n := n) fun j hj ↦ hf_get j (by dsimp [degN]; omega))
    rwa [Nat.cast_pow] at h

/-! ### 5. Adaptive Bisection Check and Proposition 3.1 -/

private def runBothCerts : Bool :=
  match buildCertLists with
  | (fSmall, cSmall) =>
    bisect1D 10 (fun I ↦ forceIv I fun I' ↦
      decide (0 ≤ I'.lo) && decide (5 * (sEval : ℤ) < (hornerPos sEval fSmall I').lo))
      0 990000 &&
    bisect1D 10 (fun I ↦ forceIv I fun I' ↦
      decide (0 ≤ I'.lo) && decide ((hornerPos sEval cSmall I').hi < -6000 * (sEval : ℤ)))
      0 990000

private theorem cert_both_ok : runBothCerts = true := by decide +kernel

private lemma scaledF_poly_eq (t : ℝ) :
    hornerReal ((List.range 42).map fun n ↦ (45 : ℝ) ^ 2 * scaledF n) (45 * t) =
      ∑ n ∈ Finset.range 42, (iteratedDeriv n laguerreF 0 / (n.factorial : ℝ)) * t ^ n := by
  rw [hornerReal_map_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [scaledF_def, mul_pow]
  field_simp [show (45 : ℝ) ^ 2 * (45 : ℝ) ^ n ≠ 0 by positivity]

private lemma scaledC_poly_eq (t : ℝ) :
    hornerReal ((List.range 42).map fun n ↦ (45 : ℝ) ^ 6 * scaledC n) (45 * t) =
      ∑ n ∈ Finset.range 42, (iteratedDeriv n curvatureC 0 / (n.factorial : ℝ)) * t ^ n := by
  rw [hornerReal_map_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [scaledC_def, mul_pow]
  field_simp [show (45 : ℝ) ^ 6 * (45 : ℝ) ^ n ≠ 0 by positivity]

/-- Local positivity certificate: $f(t) > 0$ for all $0 \le t \le 0.022$. -/
theorem local_certificate_laguerreF_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 22 / 1000) :
    0 < laguerreF t := by
  have hSe : (0 : ℕ) < sEval := by decide
  have hcert := cert_both_ok
  rw [runBothCerts, Bool.and_eq_true] at hcert
  have hpoly : (5 : ℝ) <
      hornerReal ((List.range 42).map fun n ↦ (45 : ℝ) ^ 2 * scaledF n) (45 * t) := by
    refine bisect1D_sound (S := sEval)
      (P := fun u ↦ (5 : ℝ) <
        hornerReal ((List.range 42).map fun n ↦ (45 : ℝ) ^ 2 * scaledF n) u)
      (fun I hchk u hu ↦ ?_) hcert.1 (by dsimp [sEval]; linarith)
      (by dsimp [sEval]; norm_num; linarith)
    rw [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk
    have hmem := mem_hornerPos hSe hchk.1 mem_buildCertLists.1 hu
    have hlt := lt_of_mem_lt hSe (p := 5) (q := 1) (by decide) (by simpa using hchk.2) hmem
    simpa using hlt
  rw [scaledF_poly_eq] at hpoly
  have hrem := (abs_le.mp (abs_laguerreF_sub_taylor_le ht0 ht1)).1
  linarith

/-- Local curvature certificate (Proposition 3.1): $\mathcal{C}(t) < -3613$ for all
$0 \le t \le 0.022$. -/
theorem local_certificate_curvature {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 22 / 1000) :
    curvatureC t < -3613 := by
  have hSe : (0 : ℕ) < sEval := by decide
  have hcert := cert_both_ok
  rw [runBothCerts, Bool.and_eq_true] at hcert
  have hpoly :
      hornerReal ((List.range 42).map fun n ↦ (45 : ℝ) ^ 6 * scaledC n) (45 * t) < -6000 := by
    refine bisect1D_sound (S := sEval)
      (P := fun u ↦
        hornerReal ((List.range 42).map fun n ↦ (45 : ℝ) ^ 6 * scaledC n) u < -6000)
      (fun I hchk u hu ↦ ?_) hcert.2 (by dsimp [sEval]; linarith)
      (by dsimp [sEval]; norm_num; linarith)
    rw [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk
    have hmem := mem_hornerPos hSe hchk.1 mem_buildCertLists.2 hu
    have hlt := mem_lt_of_lt hSe (p := -6000) (q := 1) (by decide) (by simpa using hchk.2) hmem
    simpa using hlt
  rw [scaledC_poly_eq] at hpoly
  have hrem := (abs_le.mp (abs_curvatureC_sub_taylor_le ht0 ht1)).2
  linarith

/-- Local strict log-concavity (Proposition 3.1): $(\log f)''(t) < 0$ for all
$0 < t \le 0.022$. -/
theorem local_certificate_main {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 22 / 1000) :
    deriv (deriv (fun x ↦ Real.log (laguerreF x))) t < 0 := by
  have hf : 0 < laguerreF t := local_certificate_laguerreF_pos ht0.le ht1
  have hC : curvatureC t < -3613 := local_certificate_curvature ht0.le ht1
  rw [deriv_deriv_log_laguerreF_eq ht0 hf]
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hf)

end Papers.arxiv_2608_19160
