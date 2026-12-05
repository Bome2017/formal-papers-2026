module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a two-color partition series and its companions", arXiv:2606.30208v1,
   https://arxiv.org/abs/2606.30208v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30208.Defs

/-!
# Analytic Identities for the Two-Color Partition Series and Its Companions

Analytic formal power series identities for George E. Andrews and Mohamed El Bachraoui,
*"On a two-color partition series and its companions"* (`arXiv:2606.30208`), proved under
standard Lean axioms over arbitrary commutative rings `R⟦X⟧` (with field quotient specializations
over `K⟦X⟧`).

## Main declarations

* `vdCount_eq_s1Count`, `vdSeries_eq_S1Series`: generating-function equivalence between strictly
  concave compositions and the two-color partition series $S_1(q)$.
* `S2Series_eq`: telescoping reduction $S_2(q) = 3(-q; q)_\infty^2 - 1 - 2 S_1(q)$.
* `qPochInf_mul_GSeries`, `HSeries_eq_thetaSeries`: bivariate $G(z)$ identity and evaluation
  $H(q) = \Theta(q)$.
* `S1Series_eq_psi_mul_Te_add`, `S1Series_eq_theta_add`, `psi_mul_TeSeries_eq`: even-odd
  companion decompositions for $S_1(q)$, $T_e(q)$, and $T_o(q)$.
* `qPochInf_X_mul_TeSeries_eq_PSeries`, `TeSeries_eq_PSeries_mul_invOfUnit`,
  `TeSeries_eq_PSeries_div`, `two_mul_X_mul_CSeries_eq`, `qPochInf_neg_sq_mul_PSeries_eq`,
  `S1Series_eq_neg_theta_add_two_mul`: closed form $T_e(q) = P(q) / (q; q)_\infty$ via Heine's
  first transformation and Ramanujan's false theta evaluation, the basic equation for $C(q)$, and
  Andrews' concave-composition formula.

## Source correspondence

Corresponds to `arXiv:2606.30208`:
* Section 1 (`rem:both-smallest`, `rem:parity-from-andrews`): `vdCount_eq_s1Count`,
  `vdSeries_eq_S1Series`, `S2Series_eq`, `S1Series_eq_neg_theta_add_two_mul`.
* Section 4 (`prop:companions`, `S1-id1`, `S1-id2`, `cor:companions`, `prop:Te-closed`,
  `Te-closed`, `C-basic`, `rem:andrews-vd-proposition`, `andrews-vd-formula`):
  `S1Series_eq_psi_mul_Te_add`, `S1Series_eq_theta_add`, `psi_mul_TeSeries_eq`,
  `qPochInf_X_mul_TeSeries_eq_PSeries`, `TeSeries_eq_PSeries_mul_invOfUnit`,
  `TeSeries_eq_PSeries_div`, `two_mul_X_mul_CSeries_eq`, `qPochInf_neg_sq_mul_PSeries_eq`.
* Section 5 (`lem:H-theta`, `H-help1`) and Section 7 (`sec:proof-Te-C`):
  `qPochInf_mul_GSeries`, `HSeries_eq_thetaSeries`.
-/

public section

namespace Papers.arxiv_2606_30208

open PowerSeries QAnalogue

/-! ### Private Algebraic and Finite-Cutoff Helpers -/

section Helpers

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (h : (X : R⟦X⟧) ^ (d + 1) ∣ f - g) : coeff d f = coeff d g := by
  have h0 := X_pow_dvd_iff.mp h d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma cc_qPochhammer {R : Type*} [CommRing R] {a : R⟦X⟧} (q : R⟦X⟧)
    (ha : constantCoeff a = 0) (n : ℕ) : constantCoeff (qPochhammer a q n) = 1 := by
  rw [qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by rw [map_sub, map_one, map_mul, ha, zero_mul, sub_zero]

private lemma invOfUnit_one_eq_of_mul_eq {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (h : a * b = 1) : invOfUnit a 1 = b := by
  refine (isUnit_iff_constantCoeff.mpr (ha ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 ha, h]

private lemma invOfUnit_one_one {R : Type*} [CommRing R] : invOfUnit (1 : R⟦X⟧) 1 = 1 :=
  invOfUnit_one_eq_of_mul_eq (by simp) (one_mul 1)

private lemma invOfUnit_one_mul {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hab : constantCoeff (a * b) = 1 := by rw [map_mul, ha, hb, mul_one]
  refine (invOfUnit_one_eq_of_mul_eq hab ?_).symm
  rw [show a * b * (invOfUnit a 1 * invOfUnit b 1) =
    (a * invOfUnit a 1) * (b * invOfUnit b 1) by ring,
    mul_invOfUnit _ 1 ha, mul_invOfUnit _ 1 hb, mul_one]

private lemma dvd_X_pow_of_cc_zero {R : Type*} [CommRing R] {z : R⟦X⟧}
    (hz : constantCoeff z = 0) {d k : ℕ} (hk : d + 1 ≤ k) :
    (X : R⟦X⟧) ^ (d + 1) ∣ z ^ k :=
  (pow_dvd_pow (X : R⟦X⟧) hk).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) k)

private noncomputable def cutoffSeries {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), f n)

private lemma coeff_cutoff_eq_of_dvd {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧) (B : ℕ → ℕ)
    (hB : ∀ d n, B d ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) {d N : ℕ} (hd : B d ≤ N) :
    coeff d (PowerSeries.mk fun k ↦ coeff k (∑ n ∈ Finset.range (B k), f n)) =
      coeff d (∑ n ∈ Finset.range N, f n) := by
  have hzero : coeff d (∑ n ∈ Finset.range N \ Finset.range (B d), f n) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
    exact X_pow_dvd_iff.mp (hB d n (by omega)) d (Nat.lt_succ_self d)
  rw [coeff_mk, ← Finset.sum_sdiff (Finset.range_mono hd), map_add, hzero, zero_add]

private lemma X_pow_dvd_cutoffSeries_sub {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) (d : ℕ) :
    (X : R⟦X⟧) ^ (d + 1) ∣ cutoffSeries f - ∑ n ∈ Finset.range (d + 1), f n := by
  rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero]
  exact coeff_cutoff_eq_of_dvd f (· + 1) hf (by omega)

private lemma coeff_mul_cutoffSeries {R : Type*} [CommRing R] (A : R⟦X⟧) (f : ℕ → R⟦X⟧)
    (hf : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f n) (d : ℕ) :
    coeff d (A * cutoffSeries f) = coeff d (A * ∑ n ∈ Finset.range (d + 1), f n) :=
  coeff_eq_of_X_pow_dvd_sub (by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right (X_pow_dvd_cutoffSeries_sub f hf d) A)

private lemma cutoffSeries_double_sum_eq {R : Type*} [CommRing R] (A₁ A₂ B : R⟦X⟧)
    (f₁ f₂ : ℕ → R⟦X⟧)
    (hf₁ : ∀ d n, d + 1 ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ f₁ n)
    (hf₂ : ∀ d m, d + 1 ≤ m → (X : R⟦X⟧) ^ (d + 1) ∣ f₂ m) (T : ℕ → ℕ → R⟦X⟧)
    (hT₁ : ∀ d n, (X : R⟦X⟧) ^ (d + 1) ∣ A₁ * f₁ n - B * ∑ m ∈ Finset.range (d + 1), T n m)
    (hT₂ : ∀ d m, (X : R⟦X⟧) ^ (d + 1) ∣ A₂ * f₂ m - B * ∑ n ∈ Finset.range (d + 1), T n m) :
    A₁ * cutoffSeries f₁ = A₂ * cutoffSeries f₂ := by
  ext d
  have hL : coeff d (A₁ * cutoffSeries f₁) =
      coeff d (B * ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), T n m) := by
    rw [coeff_mul_cutoffSeries A₁ f₁ hf₁ d, Finset.mul_sum, Finset.mul_sum]
    refine coeff_eq_of_X_pow_dvd_sub ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun n _ ↦ hT₁ d n
  have hR : coeff d (A₂ * cutoffSeries f₂) =
      coeff d (B * ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1), T n m) := by
    rw [coeff_mul_cutoffSeries A₂ f₂ hf₂ d, Finset.mul_sum, Finset.mul_sum]
    refine coeff_eq_of_X_pow_dvd_sub ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun m _ ↦ hT₂ d m
  rw [hL, hR, Finset.sum_comm]

private lemma sum_range_pair {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ r ∈ Finset.range (2 * N), f r = ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma qPochhammer_zero_left {R : Type*} [CommRing R] (q : R⟦X⟧) (n : ℕ) :
    qPochhammer (0 : R⟦X⟧) q n = 1 := by
  rw [qPochhammer_def]; exact Finset.prod_eq_one fun _ _ ↦ by simp

private lemma qPochhammer_two_mul {R : Type*} [CommRing R] (a q : R⟦X⟧) (n : ℕ) :
    qPochhammer a q (2 * n) = qPochhammer a (q ^ 2) n * qPochhammer (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, qPochhammer_succ_right,
      qPochhammer_succ_right, ih, qPochhammer_succ_right, qPochhammer_succ_right]
    rw [← pow_mul, pow_succ]
    ring

private lemma le_tri (r : ℕ) : r ≤ r * (r + 1) / 2 := by
  rcases r with _ | r
  · simp
  · have h : 2 * ((r + 1) * (r + 1 + 1) / 2) = (r + 1) * (r + 1 + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (r + 1)))
    have h2 : (r + 1) * 2 ≤ (r + 1) * (r + 1 + 1) := Nat.mul_le_mul_left (r + 1) (by omega)
    omega

private lemma tri_pred_add_self (r : ℕ) : r * (r - 1) / 2 + r = r * (r + 1) / 2 := by
  rcases r with _ | m
  · rfl
  · have h1 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
      rw [Nat.mul_comm (m + 1) m]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]; nlinarith

end Helpers

/-! ### Strictly Concave Compositions and Variant $S_2(q)$ -/

section ConcaveAndS2

private def distinctsBounded (k M a : ℕ) : Finset (Nat.Partition a) :=
  (Nat.Partition.distincts a).filter fun p ↦ ∀ x ∈ p.parts, k ≤ x ∧ x < k + M

private lemma coeff_prod_one_add_X_pow_eq_card {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    ∀ a : ℕ,
      coeff a (∏ i ∈ Finset.range M, (1 + (X : ℤ⟦X⟧) ^ (k + i))) =
        ((distinctsBounded k M a).card : ℤ) := by
  induction M with
  | zero =>
    intro a
    rw [Finset.range_zero, Finset.prod_empty, coeff_one]
    by_cases ha : a = 0
    · subst ha; simp only [↓reduceIte]
      have hcard : (distinctsBounded k 0 0).card = 1 := by
        rw [show distinctsBounded k 0 0 = {default} by
          ext p
          rw [distinctsBounded, Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun _ ↦ Subsingleton.elim p default, fun _ ↦ ?_⟩
          rw [Subsingleton.elim p default]
          refine ⟨by simp [Nat.Partition.distincts], fun x hx ↦ ?_⟩
          have hle := Multiset.le_sum_of_mem hx
          have hpos := (default : Nat.Partition 0).parts_pos hx
          rw [(default : Nat.Partition 0).parts_sum] at hle; omega]
        exact Finset.card_singleton default
      rw [hcard]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      have hempty : distinctsBounded k 0 a = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        simp only [distinctsBounded, Finset.mem_filter] at hp
        have hne : p.parts ≠ 0 := fun h0 ↦ ha (by rw [← p.parts_sum, h0, Multiset.sum_zero])
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have := hp.2 x hx; omega
      rw [hempty]; rfl
  | succ M ih =>
    intro a
    classical
    set c := k + M
    rw [Finset.prod_range_succ, mul_add, mul_one, map_add, ih a, mul_comm _ (X ^ c),
      coeff_X_pow_mul']
    by_cases hca : c ≤ a
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hca h, ih (a - c), ← Nat.cast_add]
      congr 1
      conv_rhs =>
        rw [← Finset.card_filter_add_card_filter_not (s := distinctsBounded k (M + 1) a)
          (p := fun p : Nat.Partition a ↦ c ∈ p.parts), add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · congr 1; ext p
        simp only [distinctsBounded, Finset.mem_filter, and_assoc]
        refine and_congr_right fun _ ↦ ⟨fun hb ↦ ⟨fun x hx ↦ ?_, ?_⟩, fun ⟨hb, hnc⟩ x hx ↦ ?_⟩
        · exact ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩
        · intro hc; have := (hb c hc).2; omega
        · have h1 := hb x hx
          have hne : x ≠ c := fun hxc ↦ hnc (hxc ▸ hx)
          exact ⟨h1.1, by omega⟩
      · refine (Finset.card_bij
          (fun (p : Nat.Partition a) hp ↦
            ⟨p.parts.erase c, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx), by
              simp only [distinctsBounded, Finset.mem_filter] at hp
              have hcons : c ::ₘ p.parts.erase c = p.parts := Multiset.cons_erase hp.2
              have hsum : (c ::ₘ p.parts.erase c).sum = a := hcons.symm ▸ p.parts_sum
              rw [Multiset.sum_cons] at hsum; omega⟩)
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)).symm
        · simp only [distinctsBounded, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_univ,
            true_and] at hp ⊢
          have hcons : c ::ₘ p.parts.erase c = p.parts := Multiset.cons_erase hp.2
          have hnc : c ∉ p.parts.erase c := (Multiset.nodup_cons.mp (hcons.symm ▸ hp.1.1)).1
          refine ⟨hp.1.1.erase c, fun x hx ↦ ?_⟩
          have hxmem : x ∈ p.parts := Multiset.mem_of_mem_erase hx
          have hxne : x ≠ c := fun hxc ↦ hnc (hxc ▸ hx)
          have hxb := hp.1.2 x hxmem
          exact ⟨hxb.1, by omega⟩
        · simp only [Finset.mem_filter] at hp₁ hp₂
          have hparts : p₁.parts.erase c = p₂.parts.erase c := congrArg Nat.Partition.parts heq
          exact Nat.Partition.ext (by
            rw [← Multiset.cons_erase hp₁.2, ← Multiset.cons_erase hp₂.2, hparts])
        · simp only [distinctsBounded, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_univ,
            true_and] at hq ⊢
          have hnc : c ∉ q.parts := fun hc ↦ by have := (hq.2 c hc).2; omega
          refine ⟨⟨c ::ₘ q.parts, fun hx ↦ ?_, ?_⟩, ⟨⟨?_, fun x hx ↦ ?_⟩, ?_⟩, ?_⟩
          · rcases Multiset.mem_cons.mp hx with rfl | hx
            · omega
            · exact q.parts_pos hx
          · rw [Multiset.sum_cons, q.parts_sum]; omega
          · exact Multiset.nodup_cons.mpr ⟨hnc, hq.1⟩
          · rcases Multiset.mem_cons.mp hx with rfl | hx
            · exact ⟨by omega, by omega⟩
            · exact ⟨(hq.2 x hx).1, by have := (hq.2 x hx).2; omega⟩
          · exact Multiset.mem_cons_self c q.parts
          · exact Nat.Partition.ext (Multiset.erase_cons_head c q.parts)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hca, add_zero]; congr 2
      ext p; simp only [distinctsBounded, Finset.mem_filter]
      refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
      have hle : x ≤ a := p.parts_sum ▸ Multiset.le_sum_of_mem hx
      exact and_congr_right fun _ ↦ by omega

private def distinctsGt (n a : ℕ) : Finset (Nat.Partition a) :=
  (Nat.Partition.distincts a).filter fun p ↦ ∀ x ∈ p.parts, n < x

private lemma coeff_qPochInf_neg_X_pow_eq_card (n a : ℕ) :
    coeff a (qPochInf (-(X : ℤ⟦X⟧) ^ (n + 1)) X) = ((distinctsGt n a).card : ℤ) := by
  have hprod : ∏ i ∈ Finset.range (a + 1), (1 - (-(X : ℤ⟦X⟧) ^ (n + 1)) * X ^ i) =
      ∏ i ∈ Finset.range (a + 1), (1 + (X : ℤ⟦X⟧) ^ (n + 1 + i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [neg_mul, sub_neg_eq_add, ← pow_add]
  rw [coeff_qPochInf, hprod, coeff_prod_one_add_X_pow_eq_card (by omega) (a + 1) a]
  congr 2; ext p
  simp only [distinctsBounded, distinctsGt, Finset.mem_filter]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  have hle : x ≤ a := p.parts_sum ▸ Multiset.le_sum_of_mem hx
  omega

/-- Equality $V_d(m) = s_1(m)$ between strictly concave compositions of `m` and the two-color
partition count `s1Count m`. -/
theorem vdCount_eq_s1Count (m : ℕ) : vdCount m = s1Count m := by
  suffices h : (vdCount m : ℤ) = s1Coeff m by
    exact Int.ofNat.inj (h.trans (intCast_s1Count m).symm)
  have hvd : vdCount m =
      ∑ t ∈ Finset.Nat.antidiagonalTuple 3 m,
        (distinctsGt (t 1) (t 0)).card * (distinctsGt (t 1) (t 2)).card := by
    have hset : strictlyConcaveComps m =
        (Finset.Nat.antidiagonalTuple 3 m).attach.sigma fun t ↦
          distinctsGt (t.1 1) (t.1 0) ×ˢ distinctsGt (t.1 1) (t.1 2) := by
      ext ⟨t, p₁, p₂⟩
      rw [mem_strictlyConcaveComps]
      simp [distinctsGt, and_assoc, and_left_comm]
    rw [vdCount_def, hset, Finset.card_sigma]
    simp_rw [Finset.card_product]
    exact Finset.sum_attach (Finset.Nat.antidiagonalTuple 3 m)
      (fun t ↦ (distinctsGt (t 1) (t 0)).card * (distinctsGt (t 1) (t 2)).card)
  have hbij : ∑ t ∈ Finset.Nat.antidiagonalTuple 3 m,
        (distinctsGt (t 1) (t 0)).card * (distinctsGt (t 1) (t 2)).card =
      ∑ n ∈ Finset.range (m + 1),
        ∑ uv ∈ Finset.antidiagonal (m - n),
          (distinctsGt n uv.1).card * (distinctsGt n uv.2).card := by
    rw [← Finset.sum_sigma (Finset.range (m + 1)) (fun n ↦ Finset.antidiagonal (m - n))
      (fun x ↦ (distinctsGt x.1 x.2.1).card * (distinctsGt x.1 x.2.2).card)]
    refine (Finset.sum_bij (fun x _ ↦ ![x.2.1, x.1, x.2.2]) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ heq ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)).symm
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
      dsimp; omega
    · have h0 : x₁.2.1 = x₂.2.1 := congr_fun heq 0
      have h1 : x₁.1 = x₂.1 := congr_fun heq 1
      have h2 : x₁.2.2 = x₂.2.2 := congr_fun heq 2
      rcases x₁ with ⟨n₁, u₁, v₁⟩; rcases x₂ with ⟨n₂, u₂, v₂⟩
      dsimp at h0 h1 h2; subst h0 h1 h2; rfl
    · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at ht
      refine ⟨⟨t 1, (t 0, t 2)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
        omega
      · ext i; fin_cases i <;> rfl
  rw [hvd, hbij, s1Coeff_def, coeff_S1Series, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  rw [coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, sq, coeff_mul,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  rw [coeff_qPochInf_neg_X_pow_eq_card, coeff_qPochInf_neg_X_pow_eq_card, Nat.cast_mul]

/-- Generating-function identity $v_d(q) = S_1(q)$ over any commutative ring `R`. -/
theorem vdSeries_eq_S1Series (R : Type*) [CommRing R] : vdSeries R = S1Series R := by
  ext m; rw [coeff_vdSeries, vdCount_eq_s1Count, natCast_s1Count]

/-- Telescoping reduction $S_2(q) = 3(-q; q)_\infty^2 - 1 - 2 S_1(q)$ over any commutative ring
`R`. -/
theorem S2Series_eq (R : Type*) [CommRing R] :
    S2Series R = 3 * qPochInf (-X : R⟦X⟧) X ^ 2 - 1 - 2 * S1Series R := by
  suffices h : S2Series R + 2 * S1Series R = 3 * qPochInf (-X : R⟦X⟧) X ^ 2 - 1 by
    calc S2Series R = (S2Series R + 2 * S1Series R) - 2 * S1Series R := by ring
      _ = 3 * qPochInf (-X : R⟦X⟧) X ^ 2 - 1 - 2 * S1Series R := by rw [h]
  ext d
  let P : ℕ → R⟦X⟧ := fun k ↦ qPochInf (-(X : R⟦X⟧) ^ (k + 1)) X ^ 2
  have hstep : ∀ k : ℕ,
      (X : R⟦X⟧) ^ (2 * (k + 1)) * P (k + 1) + 2 * ((X : R⟦X⟧) ^ (k + 1) * P (k + 1)) =
        P k - P (k + 1) := fun k ↦ by
    have hrec : qPochInf (-(X : R⟦X⟧) ^ (k + 1)) X =
        (1 + X ^ (k + 1)) * qPochInf (-(X : R⟦X⟧) ^ (k + 2)) X := by
      have h1 := qPochInf_eq_one_sub_mul (-(X : R⟦X⟧) ^ (k + 1)) constantCoeff_X
      simpa [sub_neg_eq_add, neg_mul, pow_succ] using h1
    dsimp only [P]; rw [hrec]; ring
  have hS1_shift : coeff d (S1Series R) =
      coeff d (P 0 + ∑ k ∈ Finset.range d, (X : R⟦X⟧) ^ (k + 1) * P (k + 1)) := by
    rw [coeff_S1Series, Finset.sum_range_succ', pow_zero, one_mul, add_comm]
  have hS2_trunc : coeff d (S2Series R) =
      coeff d (∑ k ∈ Finset.range d, (X : R⟦X⟧) ^ (2 * (k + 1)) * P (k + 1)) := by
    rw [coeff_S2Series, Finset.sum_range_succ, map_add]
    have hvan : coeff d ((X : R⟦X⟧) ^ (2 * (d + 1)) * P (d + 1)) = 0 :=
      X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _) d (Nat.lt_succ_self d)
    rw [hvan, add_zero]
  have hcomb : P 0 * 2 +
      ((∑ k ∈ Finset.range d, (X : R⟦X⟧) ^ (2 * (k + 1)) * P (k + 1)) +
        2 * ∑ k ∈ Finset.range d, (X : R⟦X⟧) ^ (k + 1) * P (k + 1)) =
      3 * P 0 - P d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hstep]
    rw [Finset.sum_range_sub' P d]; ring
  have hPd : (X : R⟦X⟧) ^ (d + 1) ∣ P d - 1 := by
    have hrec := qPochInf_eq_one_sub_mul (-(X : R⟦X⟧) ^ (d + 1)) constantCoeff_X
    rw [sub_neg_eq_add, neg_mul, ← pow_succ] at hrec
    dsimp only [P]
    rw [hrec, show ((1 + (X : R⟦X⟧) ^ (d + 1)) * qPochInf (-X ^ (d + 2)) X) ^ 2 - 1 =
      (qPochInf (-X ^ (d + 2)) X ^ 2 - 1) +
        X ^ (d + 1) * (2 + X ^ (d + 1)) * qPochInf (-X ^ (d + 2)) X ^ 2 by ring]
    refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hsub : (X : R⟦X⟧) ^ (d + 1) ∣ qPochInf (-(X : R⟦X⟧) ^ (d + 2)) X - 1 := by
      rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, coeff_qPochInf]
      have h1 := coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (n := e)
        (t := ∅) (s := Finset.range (e + 1)) (Finset.empty_subset _)
        (g := fun i : ℕ ↦ 1 - (-(X : R⟦X⟧) ^ (d + 2)) * X ^ i) fun i _ ↦ by
          rw [sub_sub_cancel_left]
          exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow X (by omega))) _)
      simpa using h1
    rw [show qPochInf (-(X : R⟦X⟧) ^ (d + 2)) X ^ 2 - 1 =
      (qPochInf (-X ^ (d + 2)) X - 1) * (qPochInf (-X ^ (d + 2)) X + 1) by ring]
    exact dvd_mul_of_dvd_left hsub _
  have h2 : coeff d (2 * S1Series R) =
      coeff d (2 * (P 0 + ∑ k ∈ Finset.range d, (X : R⟦X⟧) ^ (k + 1) * P (k + 1))) := by
    rw [← map_ofNat C 2, coeff_C_mul, coeff_C_mul, hS1_shift]
  rw [map_add, hS2_trunc, h2, ← map_add,
    show (∑ k ∈ Finset.range d, (X : R⟦X⟧) ^ (2 * (k + 1)) * P (k + 1)) +
      2 * (P 0 + ∑ k ∈ Finset.range d, (X : R⟦X⟧) ^ (k + 1) * P (k + 1)) =
      P 0 * 2 + ((∑ k ∈ Finset.range d, (X : R⟦X⟧) ^ (2 * (k + 1)) * P (k + 1)) +
        2 * ∑ k ∈ Finset.range d, (X : R⟦X⟧) ^ (k + 1) * P (k + 1)) by ring,
    hcomb]
  refine coeff_eq_of_X_pow_dvd_sub ?_
  dsimp only [P]
  rw [pow_one, show (3 * qPochInf (-X : R⟦X⟧) X ^ 2 - qPochInf (-X ^ (d + 1)) X ^ 2) -
    (3 * qPochInf (-X) X ^ 2 - 1) = -(qPochInf (-X ^ (d + 1)) X ^ 2 - 1) by ring]
  exact dvd_neg.mpr hPd

end ConcaveAndS2

/-! ### Bivariate $G(z)$ Identity and $H(q) = \Theta(q)$ -/

section HSeriesTheta

/-- Bivariate identity for $G(z) = \sum_{n \ge 0} z^n (q^{n+1}; q)_\infty^2$:
$(z; q)_\infty G(z) = (q; q)_\infty \sum_{r \ge 0} (-1)^r q^{r(r+1)/2} (z; q)_r / (q; q)_r$
whenever `constantCoeff z = 0`. -/
theorem qPochInf_mul_GSeries {R : Type*} [CommRing R] {z : R⟦X⟧} (hz : constantCoeff z = 0) :
    qPochInf z X * GSeries z =
      qPochInf (X : R⟦X⟧) X *
        PowerSeries.mk fun d ↦
          coeff d (∑ r ∈ Finset.range (d + 1),
            (-1 : R⟦X⟧) ^ r * X ^ (r * (r + 1) / 2) *
              QAnalogue.qPochhammer z X r *
              invOfUnit (QAnalogue.qPochhammer X X r) 1) := by
  rw [GSeries_def]
  let f₁ : ℕ → R⟦X⟧ := fun n ↦ z ^ n * qPochInf ((X : R⟦X⟧) ^ (n + 1)) X ^ 2
  let f₂ : ℕ → R⟦X⟧ := fun r ↦
    (-1 : R⟦X⟧) ^ r * X ^ (r * (r + 1) / 2) * qPochhammer z X r *
      invOfUnit (qPochhammer X X r) 1
  let T : ℕ → ℕ → R⟦X⟧ := fun n r ↦
    (-1 : R⟦X⟧) ^ r * X ^ (r * (r + 1) / 2) * invOfUnit (qPochhammer X X r) 1 *
      (z * X ^ r) ^ n * invOfUnit (qPochhammer X X n) 1
  change qPochInf z X * cutoffSeries f₁ = qPochInf (X : R⟦X⟧) X * cutoffSeries f₂
  refine cutoffSeries_double_sum_eq (qPochInf z X) (qPochInf (X : R⟦X⟧) X)
    (qPochInf z X * qPochInf (X : R⟦X⟧) X) f₁ f₂
    (fun d n hn ↦ dvd_mul_of_dvd_left (dvd_X_pow_of_cc_zero hz hn) _)
    (fun d r hr ↦ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X (hr.trans (le_tri r))) _) _) _)
    T (fun d n ↦ ?_) (fun d r ↦ ?_)
  · have hccn : constantCoeff (qPochhammer (X : R⟦X⟧) X n) = 1 :=
      cc_qPochhammer X constantCoeff_X n
    have hshift : qPochInf ((X : R⟦X⟧) ^ (n + 1)) X =
        qPochInf X X * invOfUnit (qPochhammer X X n) 1 := by
      have h1 := qPochInf_eq_qPochhammer_mul (X : R⟦X⟧) constantCoeff_X n
      rw [← pow_succ'] at h1
      calc qPochInf ((X : R⟦X⟧) ^ (n + 1)) X
          = qPochhammer X X n * qPochInf (X ^ (n + 1)) X * invOfUnit (qPochhammer X X n) 1 := by
              rw [mul_right_comm, mul_invOfUnit _ 1 hccn, one_mul]
        _ = qPochInf X X * invOfUnit (qPochhammer X X n) 1 := by rw [← h1]
    have heuler : (X : R⟦X⟧) ^ (d + 1) ∣
        qPochInf ((X : R⟦X⟧) ^ (n + 1)) X -
          ∑ r ∈ Finset.range (d + 1),
            (-1 : R⟦X⟧) ^ r * X ^ (r * (r + 1) / 2) * X ^ (r * n) *
              invOfUnit (qPochhammer X X r) 1 := by
      let g : ℕ → R⟦X⟧ := fun r ↦
        (-1 : R⟦X⟧) ^ r * X ^ (r * (r - 1) / 2) * ((X : R⟦X⟧) ^ (n + 1)) ^ r *
          invOfUnit (qPochhammer X X r) 1
      have hg_eq : ∀ r : ℕ, g r =
          (-1 : R⟦X⟧) ^ r * X ^ (r * (r + 1) / 2) * X ^ (r * n) *
            invOfUnit (qPochhammer X X r) 1 := fun r ↦ by
        dsimp only [g]
        rw [← pow_mul, show (n + 1) * r = r + r * n by ring, pow_add, ← mul_assoc,
          mul_assoc ((-1 : R⟦X⟧) ^ r), ← pow_add, tri_pred_add_self]
      simp_rw [← hg_eq]
      rw [qPochInf_eq_eulerQExpSeries ((X : R⟦X⟧) ^ (n + 1)) constantCoeff_X, X_pow_dvd_iff]
      intro e he
      rw [map_sub, sub_eq_zero, coeff_eulerQExpSeries]
      change coeff e (∑ r ∈ Finset.range (e + 2), g r) =
        coeff e (∑ r ∈ Finset.range (d + 1), g r)
      have hsub : Finset.range (e + 2) ⊆ Finset.range (d + 2) := Finset.range_mono (by omega)
      have h1 : coeff e (∑ r ∈ Finset.range (d + 2), g r) =
          coeff e (∑ r ∈ Finset.range (e + 2), g r) := by
        rw [← Finset.sum_sdiff hsub, map_add, add_eq_right, map_sum]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hr
        rw [hg_eq]
        exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (pow_dvd_pow X (by have := le_tri r; omega)) _) _) _) e
          (Nat.lt_succ_self e)
      rw [← h1, Finset.sum_range_succ _ (d + 1), map_add, add_eq_left, hg_eq]
      exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow X (le_tri (d + 1))) _) _) _) e he
    have hlhs : qPochInf z X * f₁ n =
        qPochInf z X * qPochInf X X * (z ^ n * invOfUnit (qPochhammer X X n) 1) *
          qPochInf (X ^ (n + 1)) X := by
      dsimp only [f₁]; rw [sq, hshift]; ring
    have hrhs : qPochInf z X * qPochInf X X * (∑ r ∈ Finset.range (d + 1), T n r) =
        qPochInf z X * qPochInf X X * (z ^ n * invOfUnit (qPochhammer X X n) 1) *
          ∑ r ∈ Finset.range (d + 1),
            (-1 : R⟦X⟧) ^ r * X ^ (r * (r + 1) / 2) * X ^ (r * n) *
              invOfUnit (qPochhammer X X r) 1 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [T]; rw [mul_pow, ← pow_mul]; ring
    rw [hlhs, hrhs, ← mul_sub]
    exact dvd_mul_of_dvd_right heuler _
  · have hzr : constantCoeff (z * (X : R⟦X⟧) ^ r) = 0 := by rw [map_mul, hz, zero_mul]
    have hqb : qPochInf z X * qBinomSeries 0 X (z * X ^ r) = qPochhammer z X r := by
      rw [qPochInf_eq_qPochhammer_mul z constantCoeff_X r, mul_assoc,
        qPochInf_mul_qBinomSeries 0 constantCoeff_X hzr, zero_mul, qPochInf_zero_left, mul_one]
    have hdvd_qb : (X : R⟦X⟧) ^ (d + 1) ∣
        qBinomSeries 0 X (z * X ^ r) -
          ∑ n ∈ Finset.range (d + 1), invOfUnit (qPochhammer X X n) 1 * (z * X ^ r) ^ n := by
      have hdef : qBinomSeries 0 X (z * X ^ r) =
          cutoffSeries (fun n ↦ invOfUnit (qPochhammer X X n) 1 * (z * X ^ r) ^ n) := by
        rw [qBinomSeries_def]; simp_rw [qPochhammer_zero_left, one_mul]; rfl
      rw [hdef]
      exact X_pow_dvd_cutoffSeries_sub _
        (fun e n hn ↦ dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hzr hn) _) d
    have hlhs : qPochInf (X : R⟦X⟧) X * f₂ r =
        qPochInf X X * ((-1 : R⟦X⟧) ^ r * X ^ (r * (r + 1) / 2) *
          invOfUnit (qPochhammer X X r) 1) * (qPochInf z X * qBinomSeries 0 X (z * X ^ r)) := by
      dsimp only [f₂]; rw [hqb]; ring
    have hrhs : qPochInf z X * qPochInf X X * (∑ n ∈ Finset.range (d + 1), T n r) =
        qPochInf X X * ((-1 : R⟦X⟧) ^ r * X ^ (r * (r + 1) / 2) *
          invOfUnit (qPochhammer X X r) 1) *
          (qPochInf z X * ∑ n ∈ Finset.range (d + 1),
            invOfUnit (qPochhammer X X n) 1 * (z * X ^ r) ^ n) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [T]; ring
    rw [hlhs, hrhs, ← mul_sub, ← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd_qb _) _

/-- Evaluation $H(q) = \Theta(q)$ over any commutative ring `R`. -/
theorem HSeries_eq_thetaSeries (R : Type*) [CommRing R] : HSeries R = thetaSeries R := by
  refine (isUnit_qPochInf (a := (X : R⟦X⟧)) (q := X) constantCoeff_X).mul_left_cancel ?_
  rw [← GSeries_X_eq_HSeries R, qPochInf_mul_GSeries constantCoeff_X, thetaSeries_def]
  congr 2; ext d; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc _ (qPochhammer (X : R⟦X⟧) X r),
    mul_invOfUnit _ 1 (cc_qPochhammer X constantCoeff_X r), mul_one]

end HSeriesTheta

/-! ### Proposition 1: Companion Decompositions for $S_1(q)$, $T_e(q)$, and $T_o(q)$ -/

section CompanionFormulas

private lemma signedS1_eq_psi_mul_Te_add {R : Type*} [CommRing R] {σ : R} (hσ : σ ^ 2 = 1) :
    cutoffSeries (fun n ↦ (X : R⟦X⟧) ^ n * qPochInf (-(C σ * X ^ (n + 1))) X ^ 2) =
      psiSeries R * TeSeries R + 2 * C σ * X * ToSeries R := by
  have hq2 : constantCoeff ((X : R⟦X⟧) ^ 2) = 0 := by simp
  let f₁ : ℕ → R⟦X⟧ := fun n ↦ (X : R⟦X⟧) ^ n * qPochInf (-(C σ * X ^ (n + 1))) X ^ 2
  let uk : ℕ → R⟦X⟧ := fun k ↦
    C (σ ^ k) * qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * qPochhammer (-1) X k * X ^ k *
      invOfUnit (qPochhammer X X k) 1 * invOfUnit (qPochInf (X ^ (k + 1)) (X ^ 2)) 1
  let T : ℕ → ℕ → R⟦X⟧ := fun n k ↦
    C (σ ^ k) * qPochhammer (-1) X k * invOfUnit (qPochhammer X X k) 1 *
      invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 * X ^ (n * (k + 1) + k)
  have hswap : cutoffSeries f₁ = cutoffSeries uk := by
    have h1 := cutoffSeries_double_sum_eq (1 : R⟦X⟧) 1 (qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2)) f₁ uk
      (fun d n hn ↦ dvd_mul_of_dvd_left (pow_dvd_pow X hn) _)
      (fun d k hk ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow X hk) _) _) _)
      T (fun d n ↦ ?_) (fun d k ↦ ?_)
    · simpa only [one_mul] using h1
    · have hcc_z : constantCoeff (C σ * (X : R⟦X⟧) ^ (n + 1)) = 0 := by simp
      have hsq : qPochInf (-(C σ * (X : R⟦X⟧) ^ (n + 1))) X ^ 2 =
          qPochInf (X ^ (2 * n + 2)) (X ^ 2) * qBinomSeries (-1) X (C σ * X ^ (n + 1)) := by
        refine (isUnit_qPochInf (q := X) hcc_z).mul_left_cancel ?_
        have hprod := qPochInf_neg_sq_eq (C σ * (X : R⟦X⟧) ^ (n + 1)) constantCoeff_X
        have hpow : (C σ * (X : R⟦X⟧) ^ (n + 1)) ^ 2 = X ^ (2 * n + 2) := by
          rw [mul_pow, ← map_pow, hσ, map_one, one_mul, ← pow_mul]; ring
        rw [hpow] at hprod
        have hqb := qPochInf_mul_qBinomSeries (-1 : R⟦X⟧) constantCoeff_X hcc_z
        rw [neg_one_mul] at hqb
        calc qPochInf (C σ * X ^ (n + 1)) X * qPochInf (-(C σ * X ^ (n + 1))) X ^ 2
            = (qPochInf (-(C σ * X ^ (n + 1))) X * qPochInf (C σ * X ^ (n + 1)) X) *
                qPochInf (-(C σ * X ^ (n + 1))) X := by ring
          _ = qPochInf (X ^ (2 * n + 2)) (X ^ 2) * qPochInf (-(C σ * X ^ (n + 1))) X := by
                rw [hprod]
          _ = qPochInf (X ^ (2 * n + 2)) (X ^ 2) *
                (qPochInf (C σ * X ^ (n + 1)) X * qBinomSeries (-1) X (C σ * X ^ (n + 1))) := by
                rw [← hqb]
          _ = qPochInf (C σ * X ^ (n + 1)) X *
                (qPochInf (X ^ (2 * n + 2)) (X ^ 2) *
                  qBinomSeries (-1) X (C σ * X ^ (n + 1))) := by ring
      have hshift : qPochInf ((X : R⟦X⟧) ^ (2 * n + 2)) (X ^ 2) =
          qPochInf (X ^ 2) (X ^ 2) * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 := by
        have hmul := qPochInf_eq_qPochhammer_mul ((X : R⟦X⟧) ^ 2) hq2 n
        rw [← pow_mul, ← pow_add, show 2 + 2 * n = 2 * n + 2 by omega] at hmul
        have hcc_p : constantCoeff (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n) = 1 :=
          cc_qPochhammer (X ^ 2) hq2 n
        calc qPochInf ((X : R⟦X⟧) ^ (2 * n + 2)) (X ^ 2)
            = qPochhammer (X ^ 2) (X ^ 2) n * qPochInf (X ^ (2 * n + 2)) (X ^ 2) *
                invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 := by
                  rw [mul_right_comm, mul_invOfUnit _ 1 hcc_p, one_mul]
          _ = qPochInf (X ^ 2) (X ^ 2) * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 := by
                rw [← hmul]
      have hdvd_qb : (X : R⟦X⟧) ^ (d + 1) ∣
          qBinomSeries (-1) X (C σ * X ^ (n + 1)) -
            ∑ k ∈ Finset.range (d + 1),
              qPochhammer (-1) X k * invOfUnit (qPochhammer X X k) 1 *
                (C σ * X ^ (n + 1)) ^ k := by
        rw [qBinomSeries_def]
        exact X_pow_dvd_cutoffSeries_sub _
          (fun e k hk ↦ dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hcc_z hk) _) d
      have hlhs : 1 * f₁ n =
          qPochInf (X ^ 2) (X ^ 2) *
            ((X : R⟦X⟧) ^ n * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1) *
            qBinomSeries (-1) X (C σ * X ^ (n + 1)) := by
        dsimp only [f₁]; rw [one_mul, hsq, hshift]; ring
      have hrhs : qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * (∑ k ∈ Finset.range (d + 1), T n k) =
          qPochInf (X ^ 2) (X ^ 2) *
            ((X : R⟦X⟧) ^ n * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1) *
            ∑ k ∈ Finset.range (d + 1),
              qPochhammer (-1) X k * invOfUnit (qPochhammer X X k) 1 *
                (C σ * X ^ (n + 1)) ^ k := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [T]
        rw [mul_pow, ← map_pow, ← pow_mul,
          show n * (k + 1) + k = n + (n + 1) * k by ring, pow_add]; ring
      rw [hlhs, hrhs, ← mul_sub]
      exact dvd_mul_of_dvd_right hdvd_qb _
    · have hcc_xk : constantCoeff ((X : R⟦X⟧) ^ (k + 1)) = 0 := by simp
      have hqb2 := qBinomSeries_eq_mul_invOfUnit (0 : R⟦X⟧) hq2 hcc_xk
      rw [zero_mul, qPochInf_zero_left, one_mul] at hqb2
      have hdvd_qb2 : (X : R⟦X⟧) ^ (d + 1) ∣
          qBinomSeries 0 (X ^ 2) (X ^ (k + 1)) -
            ∑ n ∈ Finset.range (d + 1),
              invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 * (X ^ (k + 1)) ^ n := by
        have hdef : qBinomSeries 0 (X ^ 2) ((X : R⟦X⟧) ^ (k + 1)) =
            cutoffSeries (fun n ↦
              invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 * (X ^ (k + 1)) ^ n) := by
          rw [qBinomSeries_def]; simp_rw [qPochhammer_zero_left, one_mul]; rfl
        rw [hdef]
        exact X_pow_dvd_cutoffSeries_sub _
          (fun e n hn ↦ dvd_mul_of_dvd_right (dvd_X_pow_of_cc_zero hcc_xk hn) _) d
      have hlhs : 1 * uk k =
          qPochInf (X ^ 2) (X ^ 2) *
            (C (σ ^ k) * qPochhammer (-1) X k * X ^ k * invOfUnit (qPochhammer X X k) 1) *
            qBinomSeries 0 (X ^ 2) (X ^ (k + 1)) := by
        dsimp only [uk]; rw [one_mul, hqb2]; ring
      have hrhs : qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * (∑ n ∈ Finset.range (d + 1), T n k) =
          qPochInf (X ^ 2) (X ^ 2) *
            (C (σ ^ k) * qPochhammer (-1) X k * X ^ k * invOfUnit (qPochhammer X X k) 1) *
            ∑ n ∈ Finset.range (d + 1),
              invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 * (X ^ (k + 1)) ^ n := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [T]; rw [← pow_mul, Nat.mul_comm (k + 1) n, pow_add]; ring
      rw [hlhs, hrhs, ← mul_sub]
      exact dvd_mul_of_dvd_right hdvd_qb2 _
  have heven : ∀ m : ℕ, uk (2 * m) =
      psiSeries R * (qPochhammer (-1) X (2 * m) * X ^ (2 * m) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1) := fun m ↦ by
    have hσ2 : σ ^ (2 * m) = 1 := by rw [pow_mul, hσ, one_pow]
    have hsplit_q : qPochhammer (X : R⟦X⟧) X (2 * m) =
        qPochhammer X (X ^ 2) m * qPochhammer (X ^ 2) (X ^ 2) m := by
      simpa [sq] using qPochhammer_two_mul (X : R⟦X⟧) X m
    have hcc_odd : constantCoeff (qPochhammer (X : R⟦X⟧) (X ^ 2) m) = 1 :=
      cc_qPochhammer (X ^ 2) constantCoeff_X m
    have hcc_even : constantCoeff (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) = 1 :=
      cc_qPochhammer (X ^ 2) hq2 m
    have hinv_split := (invOfUnit_one_mul hcc_odd hcc_even).symm
    rw [← hsplit_q] at hinv_split
    have hinf_odd : qPochInf (X : R⟦X⟧) (X ^ 2) =
        qPochhammer X (X ^ 2) m * qPochInf (X ^ (2 * m + 1)) (X ^ 2) := by
      have h := qPochInf_eq_qPochhammer_mul (X : R⟦X⟧) hq2 m
      rwa [← pow_mul, mul_comm X, ← pow_succ] at h
    have hcc_tail : constantCoeff (qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2)) = 1 := by simp
    have hinv_inf : invOfUnit (qPochInf ((X : R⟦X⟧) ^ (2 * m + 1)) (X ^ 2)) 1 =
        qPochhammer X (X ^ 2) m * invOfUnit (qPochInf X (X ^ 2)) 1 := by
      refine invOfUnit_one_eq_of_mul_eq hcc_tail ?_
      rw [← mul_assoc, mul_comm _ (qPochhammer X (X ^ 2) m), ← hinf_odd,
        mul_invOfUnit _ 1 (by simp)]
    dsimp only [uk]
    rw [hσ2, map_one, one_mul, hinv_split, hinv_inf, psiSeries_def]
    calc qPochInf (X ^ 2) (X ^ 2) * qPochhammer (-1) X (2 * m) * X ^ (2 * m) *
          (invOfUnit (qPochhammer X (X ^ 2) m) 1 * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1) *
          (qPochhammer X (X ^ 2) m * invOfUnit (qPochInf X (X ^ 2)) 1)
        = (qPochhammer X (X ^ 2) m * invOfUnit (qPochhammer X (X ^ 2) m) 1) *
            ((qPochInf (X ^ 2) (X ^ 2) * invOfUnit (qPochInf X (X ^ 2)) 1) *
              (qPochhammer (-1) X (2 * m) * X ^ (2 * m) *
                invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1)) := by ring
      _ = _ := by rw [mul_invOfUnit _ 1 hcc_odd, one_mul]
  have hodd : ∀ m : ℕ, uk (2 * m + 1) =
      2 * C σ * X * (X ^ (2 * m) * qPochhammer (-X) X (2 * m) *
        invOfUnit (qPochhammer X (X ^ 2) (m + 1)) 1) := fun m ↦ by
    have hσ2 : σ ^ (2 * m + 1) = σ := by rw [pow_succ, pow_mul, hσ, one_pow, one_mul]
    have hneg1 : qPochhammer (-1 : R⟦X⟧) X (2 * m + 1) = 2 * qPochhammer (-X) X (2 * m) := by
      have h := qPochhammer_succ_left (-1 : R⟦X⟧) X (2 * m)
      simpa [sub_neg_eq_add, one_add_one_eq_two] using h
    have hsplit_q : qPochhammer (X : R⟦X⟧) X (2 * m + 1) =
        qPochhammer X (X ^ 2) (m + 1) * qPochhammer (X ^ 2) (X ^ 2) m := by
      rw [qPochhammer_succ_right, show qPochhammer (X : R⟦X⟧) X (2 * m) =
        qPochhammer X (X ^ 2) m * qPochhammer (X ^ 2) (X ^ 2) m by
          simpa [sq] using qPochhammer_two_mul (X : R⟦X⟧) X m,
        qPochhammer_succ_right, ← pow_mul, ← pow_succ']
      ring
    have hcc_odd : constantCoeff (qPochhammer (X : R⟦X⟧) (X ^ 2) (m + 1)) = 1 :=
      cc_qPochhammer (X ^ 2) constantCoeff_X (m + 1)
    have hcc_even : constantCoeff (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) = 1 :=
      cc_qPochhammer (X ^ 2) hq2 m
    have hinv_split := (invOfUnit_one_mul hcc_odd hcc_even).symm
    rw [← hsplit_q] at hinv_split
    have hinf_even : qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) *
        invOfUnit (qPochInf (X ^ (2 * m + 2)) (X ^ 2)) 1 = qPochhammer (X ^ 2) (X ^ 2) m := by
      have h := qPochInf_eq_qPochhammer_mul ((X : R⟦X⟧) ^ 2) hq2 m
      rw [← pow_mul, ← pow_add, show 2 + 2 * m = 2 * m + 2 by omega] at h
      rw [h, mul_assoc, mul_invOfUnit _ 1 (by simp), mul_one]
    dsimp only [uk]
    rw [hσ2, hneg1, hinv_split]
    calc C σ * qPochInf (X ^ 2) (X ^ 2) * (2 * qPochhammer (-X) X (2 * m)) * X ^ (2 * m + 1) *
          (invOfUnit (qPochhammer X (X ^ 2) (m + 1)) 1 *
            invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1) *
          invOfUnit (qPochInf (X ^ (2 * m + 1 + 1)) (X ^ 2)) 1
        = ((qPochInf (X ^ 2) (X ^ 2) * invOfUnit (qPochInf (X ^ (2 * m + 2)) (X ^ 2)) 1) *
            invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1) *
          (2 * C σ * X * (X ^ (2 * m) * qPochhammer (-X) X (2 * m) *
            invOfUnit (qPochhammer X (X ^ 2) (m + 1)) 1)) := by
          rw [pow_succ (X : R⟦X⟧) (2 * m)]; ring
      _ = _ := by rw [hinf_even, mul_invOfUnit _ 1 hcc_even, one_mul]
  rw [hswap]; ext d
  have h2d : coeff d (cutoffSeries uk) = coeff d (∑ k ∈ Finset.range (2 * (d + 1)), uk k) :=
    coeff_cutoff_eq_of_dvd uk (· + 1)
      (fun e k hk ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow X hk) _) _) _) (by omega)
  rw [h2d, sum_range_pair, Finset.sum_add_distrib, map_add, map_add]
  exact congrArg₂ (· + ·)
    (by simp_rw [heven]; rw [← Finset.mul_sum, TeSeries_def]; exact
      (coeff_mul_cutoffSeries (psiSeries R) _
        (fun e m hm ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _) _)
        d).symm)
    (by simp_rw [hodd]; rw [← Finset.mul_sum, ToSeries_def]; exact
      (coeff_mul_cutoffSeries (2 * C σ * X) _
        (fun e m hm ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _) _)
        d).symm)

/-- Even-odd companion decomposition $S_1(q) = \Psi(q) T_e(q) + 2 q T_o(q)$ over any commutative
ring `R`. -/
theorem S1Series_eq_psi_mul_Te_add (R : Type*) [CommRing R] :
    S1Series R = psiSeries R * TeSeries R + 2 * X * ToSeries R := by
  have h := signedS1_eq_psi_mul_Te_add (R := R) (σ := 1) (one_pow 2)
  simpa [S1Series_def, cutoffSeries] using h

/-- Companion relation $\Psi(q) T_e(q) = \Theta(q) + 2 q T_o(q)$ over any commutative ring `R`. -/
theorem psi_mul_TeSeries_eq (R : Type*) [CommRing R] :
    psiSeries R * TeSeries R = thetaSeries R + 2 * X * ToSeries R := by
  have h := signedS1_eq_psi_mul_Te_add (R := R) (σ := -1) (by ring)
  have hlhs : cutoffSeries (fun n ↦ (X : R⟦X⟧) ^ n * qPochInf (-(C (-1 : R) * X ^ (n + 1))) X ^ 2) =
      HSeries R := by
    rw [HSeries_def, GSeries_def]; simp [cutoffSeries]
  rw [hlhs, HSeries_eq_thetaSeries R, map_neg, map_one] at h
  calc psiSeries R * TeSeries R
      = (psiSeries R * TeSeries R + 2 * (-1) * X * ToSeries R) + 2 * X * ToSeries R := by ring
    _ = thetaSeries R + 2 * X * ToSeries R := by rw [← h]

/-- Modulo-four companion decomposition $S_1(q) = \Theta(q) + 4 q T_o(q)$ over any commutative
ring `R`. -/
theorem S1Series_eq_theta_add (R : Type*) [CommRing R] :
    S1Series R = thetaSeries R + 4 * X * ToSeries R := by
  rw [S1Series_eq_psi_mul_Te_add R, psi_mul_TeSeries_eq R]; ring

end CompanionFormulas

/-! ### Closed Form for $T_e(q)$, Basic $C(q)$ Identity, and Concave-Composition Formula -/

section ClosedFormAndCSeries

/-- Denominator-free closed form $(q; q)_\infty T_e(q) = P(q)$ over any commutative ring `R`. -/
theorem qPochInf_X_mul_TeSeries_eq_PSeries (R : Type*) [CommRing R] :
    qPochInf (X : R⟦X⟧) X * TeSeries R = PSeries R := by
  have hq2 : constantCoeff ((X : R⟦X⟧) ^ 2) = 0 := by simp
  have hb : constantCoeff (-(X : R⟦X⟧)) = 0 := by simp
  have hTe_phi : TeSeries R = formalPhi21 (-1) (-X) 0 (X ^ 2) (X ^ 2) := by
    ext d; rw [coeff_TeSeries, coeff_formalPhi21]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsplit : qPochhammer (-1 : R⟦X⟧) X (2 * n) =
        qPochhammer (-1) (X ^ 2) n * qPochhammer (-X) (X ^ 2) n := by
      simpa using qPochhammer_two_mul (-1 : R⟦X⟧) X n
    rw [hsplit, qPochhammer_zero_left, invOfUnit_one_one, mul_one, ← pow_mul]
    ring
  have hphi_ft : formalPhi21 0 (X ^ 2) ((-1 : R⟦X⟧) * X ^ 2) (X ^ 2) (-X) =
      falseThetaSeries R := by
    ext d; rw [coeff_formalPhi21, coeff_falseThetaSeries]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [qPochhammer_zero_left, one_mul, mul_invOfUnit _ 1 (cc_qPochhammer (X ^ 2) hq2 n),
      one_mul, neg_one_mul, mul_comm]
  have hsplit_neg : qPochInf (-X : R⟦X⟧) (X ^ 2) * qPochInf (-X ^ 2) (X ^ 2) =
      qPochInf (-X) X := by
    have h := qPochInf_split_two (-X : R⟦X⟧) constantCoeff_X
    simpa [sq] using h.symm
  have hheine : qPochInf ((X : R⟦X⟧) ^ 2) (X ^ 2) * TeSeries R =
      qPochInf (-X) X * falseThetaSeries R := by
    have hh := heine_first_formalPhi21_zero_c (-1 : R⟦X⟧) hq2 hb hq2
    rw [← hTe_phi, hphi_ft, neg_one_mul, hsplit_neg] at hh
    exact hh
  calc qPochInf (X : R⟦X⟧) X * TeSeries R
      = qPochInf X (X ^ 2) * (qPochInf (X ^ 2) (X ^ 2) * TeSeries R) := by
          rw [qPochInf_split_two (X : R⟦X⟧) constantCoeff_X, ← sq, mul_assoc]
    _ = (qPochInf (-X) X * qPochInf X (X ^ 2)) * falseThetaSeries R := by
          rw [hheine]; ring
    _ = PSeries R := by
          rw [euler_qPochInf_neg_mul_odd R, one_mul, falseThetaSeries_eq_pentagonalFalseTheta R,
            PSeries_def]

/-- Unit-inverse closed form $T_e(q) = P(q) \cdot (q; q)_\infty^{-1}$ over `R⟦X⟧`. -/
theorem TeSeries_eq_PSeries_mul_invOfUnit (R : Type*) [CommRing R] :
    TeSeries R = PSeries R * invOfUnit (qPochInf (X : R⟦X⟧) X) 1 := by
  rw [← qPochInf_X_mul_TeSeries_eq_PSeries R, mul_comm (qPochInf (X : R⟦X⟧) X), mul_assoc,
    mul_invOfUnit _ 1 (by simp), mul_one]

/-- Field quotient closed form $T_e(q) = P(q) \cdot ((q; q)_\infty)^{-1}$ over `K⟦X⟧`. -/
theorem TeSeries_eq_PSeries_div (K : Type*) [Field K] :
    TeSeries K = PSeries K * (qPochInf (X : K⟦X⟧) X)⁻¹ := by
  have hcc : constantCoeff (qPochInf (X : K⟦X⟧) X) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm, qPochInf_X_mul_TeSeries_eq_PSeries]

/-- Fundamental eta-normalized companion equation
$2 q C(q) = \Psi(q) P(q) - (q; q)_\infty \Theta(q)$ over any commutative ring `R`. -/
theorem two_mul_X_mul_CSeries_eq (R : Type*) [CommRing R] :
    2 * X * CSeries R = psiSeries R * PSeries R - qPochInf (X : R⟦X⟧) X * thetaSeries R := by
  have h2To : 2 * (X : R⟦X⟧) * ToSeries R = psiSeries R * TeSeries R - thetaSeries R := by
    rw [psi_mul_TeSeries_eq R]; ring
  calc 2 * X * CSeries R
      = qPochInf (X : R⟦X⟧) X * (2 * X * ToSeries R) := by rw [CSeries_def]; ring
    _ = psiSeries R * (qPochInf X X * TeSeries R) - qPochInf X X * thetaSeries R := by
          rw [h2To]; ring
    _ = psiSeries R * PSeries R - qPochInf (X : R⟦X⟧) X * thetaSeries R := by
          rw [qPochInf_X_mul_TeSeries_eq_PSeries R]

/-- Product identity $(-q; q)_\infty^2 P(q) = \Psi(q) T_e(q)$ over any commutative ring `R`. -/
theorem qPochInf_neg_sq_mul_PSeries_eq (R : Type*) [CommRing R] :
    qPochInf (-X : R⟦X⟧) X ^ 2 * PSeries R = psiSeries R * TeSeries R := by
  have hinv : invOfUnit (qPochInf (X : R⟦X⟧) (X ^ 2)) 1 = qPochInf (-X) X :=
    invOfUnit_one_eq_of_mul_eq (by simp) (by rw [mul_comm]; exact euler_qPochInf_neg_mul_odd R)
  calc qPochInf (-X : R⟦X⟧) X ^ 2 * PSeries R
      = qPochInf (-X) X ^ 2 * (qPochInf X X * TeSeries R) := by
          rw [qPochInf_X_mul_TeSeries_eq_PSeries R]
    _ = (qPochInf (-X) X * qPochInf X (X ^ 2)) *
          (qPochInf (X ^ 2) (X ^ 2) * qPochInf (-X) X) * TeSeries R := by
          rw [qPochInf_split_two (X : R⟦X⟧) constantCoeff_X, ← sq]; ring
    _ = psiSeries R * TeSeries R := by
          rw [euler_qPochInf_neg_mul_odd R, one_mul, psiSeries_def, hinv]

/-- Andrews' concave-composition formula
$S_1(q) = -\Theta(q) + 2(-q; q)_\infty^2 P(q)$ over any commutative ring `R`. -/
theorem S1Series_eq_neg_theta_add_two_mul (R : Type*) [CommRing R] :
    S1Series R = -thetaSeries R + 2 * qPochInf (-X : R⟦X⟧) X ^ 2 * PSeries R := by
  rw [mul_assoc 2, qPochInf_neg_sq_mul_PSeries_eq R, psi_mul_TeSeries_eq R,
    S1Series_eq_theta_add R]
  ring

end ClosedFormAndCSeries

end Papers.arxiv_2606_30208
