module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "On Heights and Diameters
   of Ternary Cyclotomic and Inclusion-Exclusion Polynomials", arXiv:2602.07727,
   https://arxiv.org/abs/2602.07727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07727.Reductions

import Mathlib.Tactic.Zify

/-!
# Evaluation of Shifted Sums in Cases 1 and 2 (Sections 5.2–5.3, Lemmas 11–12)

Formalizes Sections 5.2 and 5.3 of Gennady Bachman, *On Heights and Diameters of Ternary Cyclotomic
and Inclusion-Exclusion Polynomials* (`arXiv:2602.07727`, `main.tex:626-877`), evaluating
$S(Q, R; M)$ for $(Q, R; M) \in \mathcal{M}$ in Case 1 ($l = l'$) and Case 2
($l' \in I_M, l' \ne l$).

In Case 2 (`main.tex:753-754`), for fixed $(Q, R) \in \{\pm q\} \times \{\pm r\}$, nonemptiness
holds iff $x_R \ge 2$ and $x'_Q \ge 2$ (`case2_nonempty_iff`); across all $(Q, R; M) \in
\mathcal{M}$ it is nonempty via $(-q, r)$ with maximum $0$ (`case2_max_eq_zero_all`).

## Main declarations

- `unique_dvd_r_of_mem_subRange`, `unique_dvd_q_of_mem_union`, `memM_trichotomy`: witness
  uniqueness and disjoint trichotomy of $\mathcal{M}$ into Cases 1, 2, and 3.
- `case1_constraints`, `exists_mul_qr_of_case1`, `chi_case1_add_eq_one_iff`,
  `chi_case1_add_R_add_eq_one_iff`, `chi_case1_add_Q_add_eq_zero`,
  `chi_case1_add_Q_add_R_add_eq_zero`, `shiftSum_le_of_case1`, `exists_memM_case1_eq`,
  `shiftSum_le_case1_max`, `exists_memM_case1_max`, `case1_max`: **Lemma 11** (`main.tex:626-747`)
  evaluating $S(Q, R; M)$ in Case 1.
- `case2_decomp_and_constraints`, `chi_case2_add_eq_one_iff`, `chi_case2_add_R_add_eq_one_iff`,
  `chi_case2_add_Q_add_eq_zero`, `chi_case2_add_Q_add_R_add_eq_zero`, `shiftSum_le_zero_of_case2`,
  `case2_nonempty_iff`, `case2_max_eq_zero`, `case2_max_eq_zero_all`: **Lemma 12**
  (`main.tex:749-877`) proving $S(Q, R; M) \le 0$ and characterizing attainment in Case 2.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 5.2 (`main.tex:626-747`): Lemma 11, equations `(7.1)-(7.12)`.
  - Section 5.3 (`main.tex:749-877`): Lemma 12, equations `(8.1)-(8.14)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement discrepancies.
-/

public section

namespace Papers.arxiv_2602_07727

section SharedHelpers
private theorem zhyp {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hpqr : p * q < r) : 0 < q ∧ 0 < r ∧ (3 : ℤ) ≤ p ∧ (t : ℤ) ≤ (p : ℤ) - 1 ∧ (0 : ℤ) ≤ t ∧
      (p : ℤ) ^ 2 < q ∧ (p : ℤ) * q < r ∧ (0 : ℤ) < r :=
  ⟨by nlinarith, by nlinarith, Int.ofNat_le.2 hp, by omega, by positivity,
    by exact_mod_cast hp2q, by exact_mod_cast hpqr, by nlinarith⟩
private theorem q_eq_vta {p t q : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hq_mod : q ≡ t [MOD p]) :
    (q : ℤ) = (vtaParam p q : ℤ) * p + t := by exact_mod_cast vtaParam_mul_add_t hp htp hq_mod
private theorem ediv_le_zero_of_lt {u d : ℤ} (hd : 0 < d) (hu : u < d) : u / d ≤ 0 := by
  nlinarith only [Int.mul_ediv_add_emod u d, Int.emod_nonneg u hd.ne', hd, hu]
private theorem ediv_eq_neg_one_of_neg {u d : ℤ} (hd : 0 < d) (hlo : -d ≤ u) (hhi : u < 0) :
    u / d = -1 := by
  rw [show u = (u + d) + (-1) * d by ring, Int.add_mul_ediv_right _ _ hd.ne',
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
private theorem leastResidue_le_self {u : ℤ} {m : ℕ} (hu : 0 ≤ u) : leastResidue u m ≤ u := by
  rw [leastResidue_def]; nlinarith only [Int.mul_ediv_add_emod u m,
    Int.ediv_nonneg hu (Nat.cast_nonneg m), Nat.cast_nonneg (α := ℤ) m]
private theorem leastResidue_add_of_neg {u : ℤ} {m : ℕ} (hlo : -(m : ℤ) < u) (hhi : u < 0) :
    leastResidue u m = u + m :=
  leastResidue_eq_of_modEq (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩) (by omega) (by omega)
private theorem leastResidue_sub_of_ge {u : ℤ} {m : ℕ} (hlo : (m : ℤ) ≤ u) (hhi : u < 2 * m) :
    leastResidue u m = u - m :=
  leastResidue_eq_of_modEq (Int.modEq_iff_dvd.2 ⟨1, by ring⟩) (by omega) (by omega)
private theorem xCoord_add_shift {p t q r : ℕ} (hp : 3 ≤ p) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) (u i : ℤ) :
    xCoord p q r (u + i) = leastResidue (xCoord p q r u + i) p := by
  rw [xCoord_add, xCoord_eq_leastResidue_self hp hq_mod hrt_mod i]
  exact leastResidue_eq_of_modEq_of_eq ((leastResidue_modEq i p).add_left _)
private theorem yCoord_add_shift {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) (u i : ℤ) :
    yCoord p q r (u + i) = leastResidue (yCoord p q r u - vtaParam p q * i) q := by
  rw [yCoord_add, yCoord_eq_leastResidue_neg_vta hp htp hp2q hq_mod hrt_mod i]
  exact leastResidue_eq_of_modEq_of_eq (by simpa [sub_eq_add_neg, neg_mul] using
    (leastResidue_modEq (-(vtaParam p q : ℤ) * i) q).add_left (yCoord p q r u))
private theorem fWeight_add_shift {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) (u i : ℤ) :
    fWeight p q r (u + i) = leastResidue (xCoord p q r u + i) p * q +
      leastResidue (yCoord p q r u - vtaParam p q * i) q * p := by
  rw [fWeight_def, xCoord_add_shift hp hq_mod hrt_mod, yCoord_add_shift hp htp hp2q hq_mod hrt_mod]
private theorem Q_mul_t_modEq {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) :
    xCoord p q r Q * q ≡ Q * t [ZMOD (p * q : ℕ)] := by
  rcases hQ with rfl | rfl
  · rw [xCoord_q hp htp hq_mod hrt_mod, mul_comm (t : ℤ) q]
  · rw [xCoord_neg_q hp htp hq_mod hrt_mod]; exact Int.modEq_iff_dvd.2 ⟨-1, by push_cast; ring⟩
private theorem R_eq_eps_mul {r : ℕ} (hr : 0 < r) {R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    R = (if 0 < R then (1 : ℤ) else -1) * r := by
  rcases hR with rfl | rfl
  · rw [ite_eq_left (by positivity : (0 : ℤ) < r), one_mul]
  · rw [ite_eq_right (by omega), neg_one_mul]
private theorem phiTriple_bounds {p q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) :
    (((p : ℤ) - 1) * (q - 1) - 1) * r ≤ phiTriple p q r ∧
      ((p : ℤ) - 2) * q * r + p - 1 ≤ phiTriple p q r ∧
      (phiTriple p q r : ℤ) + q + r < (p : ℤ) * q * r := by
  obtain ⟨_, _, hpz, _, _, hp2qz, hpqrz, _⟩ := zhyp (t := 0) hp (Nat.zero_le _) hp2q hpqr
  rw [phiTriple_def]; zify [show 1 ≤ p by omega, show 1 ≤ q by nlinarith, show 1 ≤ r by nlinarith]
  have h1 : (((p : ℤ) - 1) * ((q : ℤ) - 1) - 1) * r ≤
      ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) := by nlinarith only [hpz, hp2qz, hpqrz]
  have h2 : ((p : ℤ) - 2) * q * r + p - 1 ≤ (((p : ℤ) - 1) * ((q : ℤ) - 1) - 1) * r := by
    have hqp : (1 : ℤ) ≤ q - p := by nlinarith only [hpz, hp2qz]
    nlinarith [show (((p : ℤ) - 1) * ((q : ℤ) - 1) - 1) * r - (((p : ℤ) - 2) * q * r + p - 1) =
      ((q : ℤ) - p) * r - ((p : ℤ) - 1) by ring]
  have h3 : ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) + q + r < (p : ℤ) * q * r := by
    nlinarith [show (p : ℤ) * q * r - (((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) + q + r) =
      (p : ℤ) * ((q : ℤ) - 1) + (q : ℤ) * ((r : ℤ) - 2) + (r : ℤ) * ((p : ℤ) - 2) + 1 by ring]
  exact ⟨h1, le_trans h2 h1, h3⟩
private theorem coords_of_xy {p t q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) {x y : ℤ}
    (hx0 : 0 ≤ x) (hxp : x < p) (hy0 : 0 ≤ y) (hyq : y < q) :
    xCoord p q r (x * q * r + y * p * r) = x ∧ yCoord p q r (x * q * r + y * p * r) = y ∧
      chi p q r (x * q * r + y * p * r) = 1 := by
  have hq0 : 0 < q := (by nlinarith); have hr0 : 0 < r := by nlinarith
  obtain ⟨hx, hy, _, hd⟩ := crt_unique (p := p) (by omega) hq0 hr0
    (coprime_pq_of_hyp (coprime_tp_of_hyp hrt_mod) hq_mod) (coprime_qr_of_hyp hrt_mod)
    (coprime_rp_of_hyp hrt_mod) hx0 hxp hy0 hyq le_rfl (Int.ofNat_lt.2 hr0)
    (n := x * q * r + y * p * r) (z := 0) (d := 0) (by ring)
  exact ⟨hx.symm, hy.symm, (chi_eq_one_iff p q r _).2 hd.symm⟩
private theorem chi_add_R_eq_zero_iff {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {l R : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) (hl_nn : 0 ≤ l) (hl_le : l ≤ phiTriple p q r)
    (hdl : (r : ℤ) ∣ l) (hchi_l : chi p q r l = 1) : chi p q r (l + R) = 0 ↔
      xCoord p q r l + xCoord p q r R < p ∧ yCoord p q r l + yCoord p q r R < q := by
  obtain ⟨hq0, hr0, _, _, _, _, _, hr0z⟩ := zhyp hp htp hp2q hpqr
  have hf_l := fWeight_of_dvd_r hp htp hp2q hq_mod hrt_mod hl_nn hl_le hdl
  rw [hchi_l, ite_eq_left rfl, fWeight_def] at hf_l
  have hf_lR := fWeight_add_R_of_dvd_r hp htp hp2q hq_mod hrt_mod hl_nn hl_le hdl hR
  rw [fWeight_def, xCoord_add, yCoord_add] at hf_lR
  set epsR : ℤ := if 0 < R then 1 else -1; have hR_eq : R = epsR * r := R_eq_eps_mul hr0 hR
  have hl_mul := (Int.ediv_mul_cancel hdl).symm
  have hediv : (l + R) / r = l / r + epsR := by
    rw [show l + R = (l / r + epsR) * r by linear_combination hl_mul + hR_eq,
      Int.mul_ediv_cancel _ hr0z.ne']
  have hfR := fWeight_R_eq hp htp hp2q hq_mod hrt_mod hR
  have hnn_x := add_nonneg (xCoord_nonneg (p := p) (by omega) q r l)
    (xCoord_nonneg (p := p) (by omega) q r R)
  have hnn_y := add_nonneg (yCoord_nonneg p hq0 r l) (yCoord_nonneg p hq0 r R)
  constructor
  · intro h0; rw [h0, ite_eq_right (by omega : ¬ (0 : ℤ) = 1)] at hf_lR
    have hsum : leastResidue (xCoord p q r l + xCoord p q r R) p * q +
        leastResidue (yCoord p q r l + yCoord p q r R) q * p =
        (xCoord p q r l + xCoord p q r R) * q + (yCoord p q r l + yCoord p q r R) * p := by
      linarith only [hf_l, hf_lR, hediv, hfR]
    have hle1 := leastResidue_le_self (m := p) hnn_x
    have hle2 := leastResidue_le_self (m := q) hnn_y
    have hqz : (0 : ℤ) < q := Int.ofNat_lt.2 hq0; have hp0z : (0 : ℤ) < p := by omega
    have heq1 : leastResidue (xCoord p q r l + xCoord p q r R) p =
        xCoord p q r l + xCoord p q r R := by nlinarith only [hsum, hle1, hle2, hqz, hp0z]
    have heq2 : leastResidue (yCoord p q r l + yCoord p q r R) q =
        yCoord p q r l + yCoord p q r R := by nlinarith only [hsum, hle1, hle2, hqz, hp0z]
    exact ⟨heq1 ▸ leastResidue_lt _ (by omega), heq2 ▸ leastResidue_lt _ hq0⟩
  · rintro ⟨hx_lt, hy_lt⟩; refine (chi_zero_or_one p q r (l + R)).resolve_right fun h1 ↦ ?_
    rw [h1, ite_eq_left rfl, leastResidue_of_nonneg_of_lt hnn_x hx_lt,
      leastResidue_of_nonneg_of_lt hnn_y hy_lt, hediv] at hf_lR
    have hpq_pos : (0 : ℤ) < (p : ℤ) * q := by positivity
    linarith only [hf_l, hf_lR, hfR, hpq_pos]
private theorem xCoord_add_Q_lt_of_chi_zero {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {l' Q : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hl'_le : l' ≤ phiTriple p q r)
    (hdl' : (q : ℤ) ∣ l') (hchi_l' : chi p q r l' = 1) (hchi_l'Q : chi p q r (l' + Q) = 0) :
    xCoord p q r l' + xCoord p q r Q < p := by
  obtain ⟨hq0, _, hpz, _, _, hp2qz, hpqrz, hr0z⟩ := zhyp hp htp hp2q hpqr
  have hy_l' : yCoord p q r l' = 0 := by
    obtain ⟨m, rfl⟩ := hdl'; rw [mul_comm]; exact yCoord_mul_left p q r m
  have hb := (phiTriple_bounds hp hp2q hpqr).2.2
  have hf_l' := (chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod
    (by linarith only [hl'_le, hb, hpz, hp2qz, hr0z])).1 hchi_l'
  rw [fWeight_def, hy_l', zero_mul, add_zero] at hf_l'
  have hediv_ge : l' / r - 1 ≤ (l' + Q) / r := by
    by_contra hlt
    have hm := mul_le_mul_of_nonneg_left (by omega : (l' + Q) / r + 1 ≤ l' / r - 1) hr0z.le
    have hQr : -(r : ℤ) < Q := by rcases hQ with rfl | rfl <;> nlinarith only [hpz, hp2qz, hpqrz]
    linarith [Int.mul_ediv_add_emod l' r, Int.mul_ediv_add_emod (l' + Q) r,
      Int.emod_nonneg l' hr0z.ne', Int.emod_lt_of_pos (l' + Q) hr0z]
  have hl'Q_lt : l' + Q < (p : ℤ) * q * r := by
    rcases hQ with rfl | rfl <;> linarith only [hl'_le, hb, hp2qz, hpz, hr0z]
  have hf_gt : (l' + Q) / r < fWeight p q r (l' + Q) := by
    by_contra hle; exact absurd ((chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod hl'Q_lt).2
      (not_lt.1 hle)) (by omega)
  rw [fWeight_def, xCoord_add, yCoord_add, hy_l', yCoord_Q hQ, add_zero,
    leastResidue_of_nonneg_of_lt le_rfl (Int.ofNat_lt.2 hq0), zero_mul, add_zero] at hf_gt
  by_contra hge; have hx_lt := xCoord_lt (p := p) (by omega) q r l'
  have hxQ_bd := xCoord_Q_bounds hp htp hq_mod hrt_mod hQ
  rw [leastResidue_sub_of_ge (by omega) (by omega)] at hf_gt
  nlinarith only [hf_gt, hf_l', hediv_ge, hxQ_bd.2, hpz, hp2qz]
private theorem sub_Q_notMem_argRange {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M l' : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hl'_mem : l' ∈ subRange p M) (hdl' : (q : ℤ) ∣ l') : l' - Q ∉ argRange p Q R M := by
  intro hmem
  have hq_dvd_Q : (q : ℤ) ∣ Q := by
    rcases hQ with rfl | rfl <;> [exact dvd_rfl; exact dvd_neg.2 dvd_rfl]
  have hin : l' - Q ∈ ({l', l' + Q} : Finset ℤ) :=
    filter_dvd_q_eq_of_mem_subRange hp ht2 htp hp2q hrt_mod hQ hR hl'_mem hdl' ▸
      Finset.mem_filter.2 ⟨hmem, dvd_sub hdl' hq_dvd_Q⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hin
  have hQ_ne : Q ≠ 0 := (by rcases hQ with rfl | rfl <;> omega); omega
private theorem memM_of_subRange {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M l l' : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hM_phi : M ≤ phiTriple p q r) (hl_mem : l ∈ subRange p M) (hdl_r : (r : ℤ) ∣ l)
    (hchi_l : chi p q r l = 1) (hchi_lR : chi p q r (l + R) = 0)
    (hl'_mem : l' ∈ subRange p M) (hdl'_q : (q : ℤ) ∣ l') (hchi_l' : chi p q r l' = 1)
    (hchi_l'Q : chi p q r (l' + Q) = 0) : memM p q r Q R M :=
  (memM_iff p q r Q R M).2 ⟨hQ, hR, hM_phi, ⟨l, hl_mem, hdl_r, hchi_l, hchi_lR⟩,
    ⟨l', Finset.mem_union_left _ hl'_mem, hdl'_q, hchi_l', fun _ ↦ hchi_l'Q,
      fun h ↦ absurd h (sub_Q_notMem_argRange hp ht2 htp hp2q hrt_mod hQ hR hl'_mem hdl'_q)⟩⟩
private theorem chi_add_neg_iff_of_fWeight {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {l₀ i : ℤ} (hdl₀ : (r : ℤ) ∣ l₀)
    (hl₀_lt : l₀ < (p : ℤ) * q * r) (hi_lo : -(p : ℤ) < i) (hi_neg : i < 0)
    (hf₀ : fWeight p q r l₀ = if chi p q r l₀ = 1 then l₀ / r else l₀ / r + (p : ℤ) * q) :
    chi p q r (l₀ + i) = 1 ↔ (if chi p q r l₀ = 1 then
      -xCoord p q r l₀ ≤ i ∨ (q : ℤ) ≤ yCoord p q r l₀ - vtaParam p q * i
    else -xCoord p q r l₀ ≤ i ∧ (q : ℤ) ≤ yCoord p q r l₀ - vtaParam p q * i) := by
  obtain ⟨hq0, _, hpz, htpz, _, hp2qz, hpqrz, hr0z⟩ := zhyp hp htp hp2q hpqr
  have htz : (2 : ℤ) ≤ t := Int.ofNat_le.2 ht2
  rw [chi_eq_one_iff_fWeight_le_ediv hp hp2q hq_mod hrt_mod (by linarith)]
  set k₀ := l₀ / (r : ℤ); have hl₀_eq : l₀ = k₀ * r := (Int.ediv_mul_cancel hdl₀).symm
  have hediv : (l₀ + i) / r = k₀ - 1 := by
    rw [show l₀ + i = i + k₀ * r by rw [hl₀_eq]; ring, Int.add_mul_ediv_right _ _ hr0z.ne',
      ediv_eq_neg_one_of_neg hr0z (by nlinarith only [hpz, hp2qz, hpqrz, hi_lo]) hi_neg]; ring
  set c0 : ℤ := if chi p q r l₀ = 1 then 0 else 1
  set cx : ℤ := if -xCoord p q r l₀ ≤ i then 0 else 1
  set cy : ℤ := if (q : ℤ) ≤ yCoord p q r l₀ - vtaParam p q * i then 1 else 0
  have hf₀' : xCoord p q r l₀ * q + yCoord p q r l₀ * p = k₀ + c0 * ((p : ℤ) * q) := by
    rw [fWeight_def] at hf₀; rw [hf₀]; dsimp [k₀, c0]; split_ifs <;> ring
  have hq_eq : (q : ℤ) = (vtaParam p q : ℤ) * p + t := by
    exact_mod_cast vtaParam_mul_add_t hp htp hq_mod
  have hx0 := xCoord_nonneg (p := p) (by omega) q r l₀
  have hxp := xCoord_lt (p := p) (by omega) q r l₀
  have hy0 := yCoord_nonneg p hq0 r l₀; have hyq := yCoord_lt p hq0 r l₀
  have hv0 : (0 : ℤ) ≤ vtaParam p q := by positivity
  have hx_res : leastResidue (xCoord p q r l₀ + i) p = xCoord p q r l₀ + i + cx * p := by
    dsimp [cx]; split_ifs <;>
      [rw [leastResidue_of_nonneg_of_lt (by omega) (by omega)];
       rw [leastResidue_add_of_neg (by omega) (by omega)]] <;> ring
  have hy_res : leastResidue (yCoord p q r l₀ - vtaParam p q * i) q =
      yCoord p q r l₀ - vtaParam p q * i - cy * q := by
    dsimp [cy]; split_ifs with hyc
    · rw [leastResidue_sub_of_ge hyc (by nlinarith only [hyq, hi_lo, hq_eq, htz, hv0])]; ring
    · rw [leastResidue_of_nonneg_of_lt (by nlinarith only [hy0, hi_neg, hv0]) (by omega)]; ring
  have hf_eq : fWeight p q r (l₀ + i) = k₀ + i * t + (c0 + cx - cy) * ((p : ℤ) * q) := by
    rw [fWeight_add_shift hp htp hp2q hq_mod hrt_mod l₀ i, hx_res, hy_res]
    linear_combination hf₀' + i * hq_eq
  have hit_lo : -(((p : ℤ) - 1) ^ 2) ≤ i * t := (by nlinarith only [hi_lo, htpz, htz, hpz])
  have hit_hi : i * t ≤ -2 := (by nlinarith only [hi_neg, htz])
  have hpq_gt : ((p : ℤ) - 1) ^ 2 < (p : ℤ) * q := (by nlinarith only [hpz, hp2qz])
  have hpq_nn : (0 : ℤ) ≤ (p : ℤ) * q := by positivity
  rw [hf_eq, hediv]
  have hle_iff : k₀ + i * t + (c0 + cx - cy) * ((p : ℤ) * q) ≤ k₀ - 1 ↔ c0 + cx - cy ≤ 0 :=
    ⟨fun hle ↦ by by_contra hgt
                  have hm := mul_le_mul_of_nonneg_right (by omega : 1 ≤ c0 + cx - cy) hpq_nn
                  linarith only [hle, hm, hit_lo, hpq_gt],
     fun hle ↦ by have hm := mul_le_mul_of_nonneg_right hle hpq_nn; linarith only [hm, hit_hi]⟩
  rw [hle_iff]; dsimp only [c0, cx, cy]; split_ifs <;> omega
private theorem chi_add_eq_one_iff_of_dvd_r_chi_one {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {l₀ i : ℤ} (hdl₀ : (r : ℤ) ∣ l₀) (hl₀_nn : 0 ≤ l₀)
    (hl₀_phi : l₀ ≤ phiTriple p q r) (hchi : chi p q r l₀ = 1) (hi_lo : -(p : ℤ) < i)
    (hi_hi : i < p) : chi p q r (l₀ + i) = 1 ↔
      i ≤ 0 ∧ (-xCoord p q r l₀ ≤ i ∨ (q : ℤ) ≤ yCoord p q r l₀ - vtaParam p q * i) := by
  rcases lt_trichotomy 0 i with hi_pos | rfl | hi_neg
  · have h0 := chi_add_pos_eq_zero_of_dvd_r hp htp hp2q (by nlinarith) hq_mod hrt_mod hdl₀ hl₀_phi
      hi_pos hi_hi; omega
  · rw [add_zero]; have hx0 := xCoord_nonneg (p := p) (by omega) q r l₀
    exact ⟨fun _ ↦ ⟨le_rfl, Or.inl (by omega)⟩, fun _ ↦ hchi⟩
  · have hqr_nn : (0 : ℤ) ≤ (q : ℤ) + r := by positivity
    rw [chi_add_neg_iff_of_fWeight hp ht2 htp hp2q hpqr hq_mod hrt_mod hdl₀
      (by linarith only [hl₀_phi, (phiTriple_bounds hp hp2q hpqr).2.2, hqr_nn]) hi_lo hi_neg
      (fWeight_of_dvd_r hp htp hp2q hq_mod hrt_mod hl₀_nn hl₀_phi hdl₀), ite_eq_left hchi]
    exact ⟨fun h ↦ ⟨hi_neg.le, h⟩, fun h ↦ h.2⟩
private theorem chi_add_R_add_eq_one_iff_of_lt {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {l R i : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hl_nn : 0 ≤ l) (hl_phi : l ≤ phiTriple p q r) (hdl : (r : ℤ) ∣ l) (hchi_l : chi p q r l = 1)
    (hx_lt : xCoord p q r l + xCoord p q r R < p) (hy_lt : yCoord p q r l + yCoord p q r R < q)
    (hi_lo : -(p : ℤ) < i) (hi_hi : i < p) : chi p q r (l + R + i) = 1 ↔ i < 0 ∧
      -xCoord p q r l - xCoord p q r R ≤ i ∧
      (q : ℤ) ≤ yCoord p q r l + yCoord p q r R - vtaParam p q * i := by
  have hq0 : 0 < q := by nlinarith
  have hchi0 := (chi_add_R_eq_zero_iff hp htp hp2q hpqr hq_mod hrt_mod hR hl_nn hl_phi hdl
    hchi_l).2 ⟨hx_lt, hy_lt⟩
  rcases lt_trichotomy 0 i with hi_pos | rfl | hi_neg
  · have h0 := chi_add_R_add_pos_eq_zero_of_dvd_r hp htp hp2q (by nlinarith) hq_mod hrt_mod hdl
      hl_phi hR hi_pos hi_hi; omega
  · rw [add_zero]; omega
  · have hr_dvd_R : (r : ℤ) ∣ R := by
      rcases hR with rfl | rfl <;> [exact dvd_rfl; exact dvd_neg.2 dvd_rfl]
    have hb := (phiTriple_bounds hp hp2q hpqr).2.2
    have hq_nn : (0 : ℤ) ≤ q := (by positivity); have hr_nn : (0 : ℤ) ≤ r := by positivity
    have hlR_lt : l + R < (p : ℤ) * q * r := by
      rcases hR with rfl | rfl <;> linarith only [hl_phi, hb, hq_nn, hr_nn]
    have hx_lR : xCoord p q r (l + R) = xCoord p q r l + xCoord p q r R := by
      rw [xCoord_add, leastResidue_of_nonneg_of_lt (add_nonneg
        (xCoord_nonneg (p := p) (by omega) q r l) (xCoord_nonneg (p := p) (by omega) q r R)) hx_lt]
    have hy_lR : yCoord p q r (l + R) = yCoord p q r l + yCoord p q r R := by
      rw [yCoord_add, leastResidue_of_nonneg_of_lt
        (add_nonneg (yCoord_nonneg p hq0 r l) (yCoord_nonneg p hq0 r R)) hy_lt]
    rw [chi_add_neg_iff_of_fWeight hp ht2 htp hp2q hpqr hq_mod hrt_mod (dvd_add hdl hr_dvd_R)
      hlR_lt hi_lo hi_neg (fWeight_add_R_of_dvd_r hp htp hp2q hq_mod hrt_mod hl_nn hl_phi hdl hR),
      ite_eq_right (by omega : ¬ chi p q r (l + R) = 1), hx_lR, hy_lR,
      show -(xCoord p q r l + xCoord p q r R) = -xCoord p q r l - xCoord p q r R by ring]
    exact ⟨fun h ↦ ⟨hi_neg, h⟩, fun h ↦ h.2⟩
private theorem yCoord_R_shift_ge_iff {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R b i : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    ((q : ℤ) ≤ yCoord p q r R - vtaParam p q * i ↔ i ≤ -xCoord p q r R - 1) ∧
      ((q : ℤ) ≤ vtaParam p q * b + t + yCoord p q r R - vtaParam p q * i ↔
        i ≤ -xCoord p q r R + b) := by
  have hyR_rel := xCoord_R_mul_vta_add_yCoord_R hp htp hp2q hq_mod hrt_mod hR
  have ht_cop := coprime_tp_of_hyp hrt_mod
  have h0e := etaSigned_pos hp ht2 htp ht_cop R; have hte := etaSigned_lt_t hp ht2 htp ht_cop R
  have hv_ge : (p : ℤ) ≤ vtaParam p q := Int.ofNat_le.2 (p_le_vtaParam hp htp hq_mod hp2q)
  have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp; have htpz : (t : ℤ) ≤ (p : ℤ) - 1 := by omega
  have hd1 : yCoord p q r R - vtaParam p q * i - q =
      vtaParam p q * (-xCoord p q r R - i) - etaSigned p t R := by linear_combination hyR_rel
  have hd2 : vtaParam p q * b + t + yCoord p q r R - vtaParam p q * i - q =
      vtaParam p q * (b - xCoord p q r R - i) + (t - etaSigned p t R) := by
    linear_combination hyR_rel
  exact ⟨⟨fun hge ↦ by by_contra hgt; have h0 : -xCoord p q r R - i ≤ 0 := by omega
                       nlinarith only [hge, hd1, h0, hv_ge, h0e, hpz],
          fun hle ↦ by have h1 : 1 ≤ -xCoord p q r R - i := by omega
                       nlinarith only [hd1, h1, hv_ge, hte, htpz, hpz]⟩,
         ⟨fun hge ↦ by by_contra hgt; have hm1 : b - xCoord p q r R - i ≤ -1 := by omega
                       nlinarith only [hge, hd2, hm1, hv_ge, h0e, htpz, hpz],
          fun hle ↦ by have h0 : 0 ≤ b - xCoord p q r R - i := by omega
                       nlinarith only [hd2, h0, hv_ge, hte, hpz]⟩⟩
private theorem chi_add_Q_S_eq_zero {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q S m j i : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ))
    (hS : S = 0 ∨ S = (r : ℤ) ∨ S = -(r : ℤ)) (hm0 : 0 ≤ m) (hmQ : m + xCoord p q r Q < p)
    (hj0 : 0 ≤ j) (hj_hi : j ≤ (p : ℤ) - 1) (hi_lo : -(p : ℤ) < i) (hji_lt : j + i < p) :
    chi p q r ((m * q + j * t) * r + Q + S + i) = 0 := by
  obtain ⟨_, _, hpz, htpz, ht0, hp2qz, hpqrz, hr0z⟩ := zhyp hp htp hp2q hpqr
  have hxQ_bd := xCoord_Q_bounds hp htp hq_mod hrt_mod hQ; have hm_le : m ≤ (p : ℤ) - 2 := by omega
  set k := m * (q : ℤ) + j * t; have hi_hi : i < p := by omega
  have hk0 : 0 ≤ k := by dsimp [k]; nlinarith only [hm0, hj0, ht0, hp2qz, hpz]
  have hjt : j * (t : ℤ) ≤ ((p : ℤ) - 1) ^ 2 := by nlinarith only [hj_hi, htpz, ht0, hpz]
  have hjit : (j + i) * (t : ℤ) ≤ ((p : ℤ) - 1) ^ 2 := by nlinarith only [hji_lt, htpz, ht0, hpz]
  have hk_le : k ≤ ((p : ℤ) - 1) * (q - 1) - 1 := by
    dsimp [k]; nlinarith only [hm_le, hjt, hp2qz, hpz]
  have hrt_z : (r : ℤ) * t ≡ 1 [ZMOD (p * q : ℕ)] := by exact_mod_cast hrt_mod
  obtain ⟨eps, hS_eq, heps_mod, heps_lo, heps_hi⟩ : ∃ eps : ℤ,
      S = eps * r ∧ eps ≡ S * t [ZMOD (p * q : ℕ)] ∧ -1 ≤ eps ∧ eps ≤ 1 := by
    rcases hS with rfl | rfl | rfl
    · exact ⟨0, by ring, by simp [Int.ModEq], by omega, by omega⟩
    · exact ⟨1, by ring, hrt_z.symm, by omega, by omega⟩
    · exact ⟨-1, by ring, by simpa [neg_mul] using hrt_z.symm.neg, by omega, by omega⟩
  have hn_lt : k * r + Q + S + i < (p : ℤ) * q * r := by
    have hmul := mul_le_mul_of_nonneg_right hk_le hr0z.le
    have hS_hi : S ≤ r := by rw [hS_eq]; nlinarith only [heps_hi, hr0z]
    rcases hQ with rfl | rfl <;> nlinarith only [hmul, hS_hi, hpz, hp2qz, hpqrz, hi_hi, hr0z]
  set w := k + xCoord p q r Q * q + eps + i * t
  have hmod : w ≡ (k * r + Q + S + i) * t [ZMOD (p * q : ℕ)] := by
    have hk_mod : k ≡ k * ((r : ℤ) * t) [ZMOD (p * q : ℕ)] := by simpa using hrt_z.symm.mul_left k
    simpa [w, add_mul, mul_assoc] using
      ((hk_mod.add (Q_mul_t_modEq hp htp hq_mod hrt_mod hQ)).add heps_mod).add_right (i * t)
  have hit_lo : -(((p : ℤ) - 1) ^ 2) ≤ i * t := by nlinarith only [hi_lo, htpz, ht0, hpz]
  have hw_gt : k + eps < w := by dsimp [w]; nlinarith only [hxQ_bd.1, hit_lo, hp2qz, hpz]
  have hediv_le : (k * r + Q + S + i) / r ≤ k + eps := by
    rw [show k * r + Q + S + i = (Q + i) + (k + eps) * r by rw [hS_eq]; ring,
      Int.add_mul_ediv_right _ _ hr0z.ne']
    have hQi : Q + i < r := by
      rcases hQ with rfl | rfl <;> nlinarith only [hpz, hp2qz, hpqrz, hi_hi]
    linarith [ediv_le_zero_of_lt hr0z hQi]
  have hw_lt_pq : w < ((p * q : ℕ) : ℤ) := by
    push_cast; dsimp [w, k]; nlinarith only [hmQ, hjit, heps_hi, hp2qz, hpz]
  have hres : leastResidue ((k * r + Q + S + i) * t) (p * q) = w :=
    leastResidue_eq_of_modEq hmod (by nlinarith only [hw_gt, hk0, heps_lo]) hw_lt_pq
  refine (chi_zero_or_one p q r _).resolve_right fun h1 ↦ ?_
  have hle := ((chi_eq_one_iff_leastResidue_le_ediv hp htp hp2q hq_mod hrt_mod hn_lt).1 h1).2
  linarith only [hle, hres, hw_gt, hediv_le]
private theorem sum_Icc_boole (L U A B : ℤ) :
    (∑ i ∈ Finset.Icc L U, if A ≤ i ∧ i ≤ B then (1 : ℤ) else 0) =
      max 0 (min U B - max L A + 1) := by
  have h : (Finset.Icc L U).filter (fun i ↦ A ≤ i ∧ i ≤ B) = Finset.Icc (max L A) (min U B) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [Finset.sum_boole, h, Int.card_Icc]; omega
private theorem sum_Icc_zero_one_iff {L U A B : ℤ} {g : ℤ → ℤ}
    (h01 : ∀ i, g i = 0 ∨ g i = 1) (hiff : ∀ i, L ≤ i → i ≤ U → (g i = 1 ↔ A ≤ i ∧ i ≤ B)) :
    ∑ i ∈ Finset.Icc L U, g i = max 0 (min U B - max L A + 1) := by
  rw [← sum_Icc_boole L U A B]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hL, hU⟩ := Finset.mem_Icc.1 hi
  by_cases h : A ≤ i ∧ i ≤ B
  · rw [ite_eq_left h, (hiff i hL hU).2 h]
  · rw [ite_eq_right h]; exact (h01 i).resolve_right fun h1 ↦ h ((hiff i hL hU).1 h1)
private theorem sum_Icc_zero_one_or {L U A₁ B₁ A₂ B₂ : ℤ} {g : ℤ → ℤ} (hdisj : B₁ < A₂)
    (h01 : ∀ i, g i = 0 ∨ g i = 1)
    (hiff : ∀ i, L ≤ i → i ≤ U → (g i = 1 ↔ (A₁ ≤ i ∧ i ≤ B₁) ∨ (A₂ ≤ i ∧ i ≤ B₂))) :
    ∑ i ∈ Finset.Icc L U, g i =
      max 0 (min U B₁ - max L A₁ + 1) + max 0 (min U B₂ - max L A₂ + 1) := by
  rw [← sum_Icc_boole L U A₁ B₁, ← sum_Icc_boole L U A₂ B₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; obtain ⟨hL, hU⟩ := Finset.mem_Icc.1 hi
  by_cases h1 : A₁ ≤ i ∧ i ≤ B₁
  · rw [ite_eq_left h1, ite_eq_right (by omega), (hiff i hL hU).2 (Or.inl h1), add_zero]
  · rw [ite_eq_right h1, zero_add]; by_cases h2 : A₂ ≤ i ∧ i ≤ B₂
    · rw [ite_eq_left h2, (hiff i hL hU).2 (Or.inr h2)]
    · rw [ite_eq_right h2]; exact (h01 i).resolve_right fun hg ↦ ((hiff i hL hU).1 hg).elim h1 h2
private theorem shiftSum_eq_sub_of_Q_zero {p q r : ℕ} {Q R l k : ℤ}
    (hQ0 : ∀ i, k - p + 1 ≤ i → i ≤ k → chi p q r (l + Q + i) = 0)
    (hQR0 : ∀ i, k - p + 1 ≤ i → i ≤ k → chi p q r (l + Q + R + i) = 0) :
    shiftSum p q r Q R (l + k) = (∑ i ∈ Finset.Icc (k - p + 1) k, chi p q r (l + i)) -
      (∑ i ∈ Finset.Icc (k - p + 1) k, chi p q r (l + R + i)) := by
  rw [shiftSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_nbij' (fun n ↦ n - l) (fun i ↦ l + i)
    (fun n hn ↦ by rw [mem_subRange] at hn; rw [Finset.mem_Icc]; omega)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [mem_subRange]; omega)
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) fun n hn ↦ ?_
  rw [mem_subRange] at hn
  have h1 : chi p q r n = chi p q r (l + (n - l)) := congrArg _ (by ring)
  have h2 : chi p q r (n + Q) = 0 := by
    rw [show n + Q = l + Q + (n - l) by ring]; exact hQ0 _ (by omega) (by omega)
  have h3 : chi p q r (n + R) = chi p q r (l + R + (n - l)) := congrArg _ (by ring)
  have h4 : chi p q r (n + Q + R) = 0 := by
    rw [show n + Q + R = l + Q + R + (n - l) by ring]; exact hQR0 _ (by omega) (by omega)
  rw [h2, h3, h4, h1]; ring
end SharedHelpers

section UniquenessAndTrichotomy
/-- In any interval $I_M = (M - p, M]$ with $p < r$, a multiple of $r$ is unique. -/
theorem unique_dvd_r_of_mem_subRange {p r : ℕ} (hpr_lt : p < r) {M l₁ l₂ : ℤ}
    (hl₁ : l₁ ∈ subRange p M) (hdl₁ : (r : ℤ) ∣ l₁)
    (hl₂ : l₂ ∈ subRange p M) (hdl₂ : (r : ℤ) ∣ l₂) : l₁ = l₂ := by
  rw [mem_subRange] at hl₁ hl₂; obtain ⟨k, hk⟩ := dvd_sub hdl₁ hdl₂
  have hk0 : k = 0 := (by nlinarith only [hl₁.1, hl₁.2, hl₂.1, hl₂.2, hk, hpr_lt])
  rw [hk0, mul_zero] at hk; omega

/-- Under the Section 5 hypotheses, $I_M \cup I_{M+Q+R}$ contains at most one multiple of $q$. -/
theorem unique_dvd_q_of_mem_union {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M l₁ l₂ : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (hl₁ : l₁ ∈ subRange p M ∪ subRange p (M + Q + R)) (hdl₁ : (q : ℤ) ∣ l₁)
    (hl₂ : l₂ ∈ subRange p M ∪ subRange p (M + Q + R)) (hdl₂ : (q : ℤ) ∣ l₂) : l₁ = l₂ := by
  obtain ⟨_, _, hpz, _, _, hp2qz, hpqrz, _⟩ := zhyp hp htp hp2q hpqr
  have hne_shift (Q' : ℤ) (hQ' : Q' = (q : ℤ) ∨ Q' = -(q : ℤ))
      (h : l₁ + Q' ∈ subRange p M ∪ subRange p (M + Q + R)) : False := by
    rw [Finset.mem_union, mem_subRange, mem_subRange] at hl₁ h
    rcases hQ with rfl | rfl <;> rcases hQ' with rfl | rfl <;> rcases hR with rfl | rfl <;>
      rcases hl₁ with h₁ | h₁ <;> rcases h with h₂ | h₂ <;>
      nlinarith only [hpz, hp2qz, hpqrz, h₁, h₂]
  have hl₂_arg : l₂ ∈ argRange p Q R M :=
    (Finset.mem_union.1 hl₂).elim (fun h ↦ mem_argRange.2 (Or.inl h))
      (fun h ↦ mem_argRange.2 (Or.inr (Or.inr (Or.inr h))))
  rcases Finset.mem_union.1 hl₁ with h₁ | h₁
  · have hin : l₂ ∈ ({l₁, l₁ + Q} : Finset ℤ) :=
      filter_dvd_q_eq_of_mem_subRange hp ht2 htp hp2q hrt_mod hQ hR h₁ hdl₁ ▸
        Finset.mem_filter.2 ⟨hl₂_arg, hdl₂⟩
    rcases Finset.mem_insert.1 hin with rfl | hin'
    · rfl
    · rw [Finset.mem_singleton] at hin'; subst hin'; exact False.elim (hne_shift Q hQ hl₂)
  · have hin : l₂ ∈ ({l₁, l₁ - Q} : Finset ℤ) :=
      filter_dvd_q_eq_of_mem_subRange_add hp ht2 htp hp2q hrt_mod hQ hR h₁ hdl₁ ▸
        Finset.mem_filter.2 ⟨hl₂_arg, hdl₂⟩
    rcases Finset.mem_insert.1 hin with rfl | hin'
    · rfl
    · rw [Finset.mem_singleton] at hin'; subst hin'; rw [sub_eq_add_neg] at hl₂
      have hQ' : -Q = (q : ℤ) ∨ -Q = -(q : ℤ) := (by rcases hQ with rfl | rfl <;> simp)
      exact False.elim (hne_shift (-Q) hQ' hl₂)

/-- Decomposition of any $(Q, R; M) \in \mathcal{M}$ into Cases 1, 2, and 3. -/
theorem memM_trichotomy {p q r : ℕ} {Q R M : ℤ} (hM : memM p q r Q R M) :
    (∃ l ∈ subRange p M, (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l ∧
      chi p q r l = 1 ∧ chi p q r (l + R) = 0 ∧ chi p q r (l + Q) = 0) ∨
    (∃ l ∈ subRange p M, ∃ l' ∈ subRange p M, l' ≠ l ∧ (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l' ∧
      chi p q r l = 1 ∧ chi p q r l' = 1 ∧
      chi p q r (l + R) = 0 ∧ chi p q r (l' + Q) = 0) ∨
    (∃ l ∈ subRange p M, ∃ l' ∈ subRange p (M + Q + R), (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l' ∧
      chi p q r l = 1 ∧ chi p q r l' = 1 ∧
      chi p q r (l + R) = 0 ∧ chi p q r (l' - Q) = 0) := by
  obtain ⟨_, _, _, ⟨l, hl_mem, hdl, hchi_l, hchi_lR⟩,
    ⟨l', hl'_union, hdl', hchi_l', hl'Q_add, hl'Q_sub⟩⟩ := (memM_iff p q r Q R M).1 hM
  rcases Finset.mem_union.1 hl'_union with hl'_M | hl'_MQR
  · have hchi_l'Q : chi p q r (l' + Q) = 0 := hl'Q_add (mem_argRange.2 (Or.inr (Or.inl
      (mem_subRange.2 (by rw [mem_subRange] at hl'_M; omega)))))
    by_cases heq : l' = l
    · subst heq; exact Or.inl ⟨l', hl'_M, hdl, hdl', hchi_l, hchi_lR, hchi_l'Q⟩
    · exact Or.inr (Or.inl
        ⟨l, hl_mem, l', hl'_M, heq, hdl, hdl', hchi_l, hchi_l', hchi_lR, hchi_l'Q⟩)
  · have hchi_l'Q : chi p q r (l' - Q) = 0 := hl'Q_sub (mem_argRange.2 (Or.inr (Or.inr (Or.inl
      (mem_subRange.2 (by rw [mem_subRange] at hl'_MQR; omega))))))
    exact Or.inr (Or.inr ⟨l, hl_mem, l', hl'_MQR, hdl, hdl', hchi_l, hchi_l', hchi_lR, hchi_l'Q⟩)

private theorem memM_dvd_r_props {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (ht_cop : t.Coprime p)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R M l : ℤ} (hM : memM p q r Q R M) (hl_mem : l ∈ subRange p M) (hdl_r : (r : ℤ) ∣ l) :
    0 ≤ l ∧ l ≤ phiTriple p q r ∧ chi p q r l = 1 ∧
      xCoord p q r l + xCoord p q r R < p ∧ yCoord p q r l + yCoord p q r R < q := by
  obtain ⟨_, hR, hM_le, ⟨l₀, hl₀_mem, hdl₀, hchi_l₀, hchi_l₀R⟩, _⟩ := (memM_iff p q r Q R M).1 hM
  obtain rfl : l = l₀ := unique_dvd_r_of_mem_subRange (by nlinarith) hl_mem hdl_r hl₀_mem hdl₀
  have hl_nn : 0 ≤ l := by
    by_contra hneg
    have h0 := chi_of_neg (p := p) (by omega) (by nlinarith) (by nlinarith)
      (coprime_pq_of_hyp ht_cop hq_mod) (coprime_qr_of_hyp hrt_mod) (coprime_rp_of_hyp hrt_mod)
      (not_le.1 hneg); omega
  have hl_le : l ≤ phiTriple p q r := le_trans (mem_subRange.1 hl_mem).2 hM_le
  exact ⟨hl_nn, hl_le, hchi_l₀,
    (chi_add_R_eq_zero_iff hp htp hp2q hpqr hq_mod hrt_mod hR hl_nn hl_le hdl_r hchi_l₀).1 hchi_l₀R⟩

private theorem memM_dvd_q_props {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R M l' : ℤ} (hM : memM p q r Q R M) (hl'_mem : l' ∈ subRange p M) (hdl'_q : (q : ℤ) ∣ l') :
    chi p q r l' = 1 ∧ xCoord p q r l' + xCoord p q r Q < p := by
  obtain ⟨hQ, hR, hM_le, _, ⟨l'₀, hl'₀_mem, hdl'₀, hchi_l'₀, hl'₀Q_add, _⟩⟩ :=
    (memM_iff p q r Q R M).1 hM
  obtain rfl : l' = l'₀ := unique_dvd_q_of_mem_union hp ht2 htp hp2q hpqr hrt_mod hQ hR
    (Finset.mem_union_left _ hl'_mem) hdl'_q hl'₀_mem hdl'₀
  have hchi_l'Q : chi p q r (l' + Q) = 0 := hl'₀Q_add (mem_argRange.2 (Or.inr (Or.inl
    (mem_subRange.2 (by rw [mem_subRange] at hl'_mem; omega)))))
  exact ⟨hchi_l'₀, xCoord_add_Q_lt_of_chi_zero hp htp hp2q hpqr hq_mod hrt_mod hQ
    (le_trans (mem_subRange.1 hl'_mem).2 hM_le) hdl'_q hchi_l'₀ hchi_l'Q⟩
end UniquenessAndTrichotomy

section Case1Lemma11
/-- **Lemma 11**, equation `(7.1)` (`main.tex:630-633`). -/
theorem case1_constraints {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M a : ℤ} (hM : memM p q r Q R M)
    (hl_mem : a * q * r ∈ subRange p M) :
    0 ≤ a ∧ a ≤ xPrime p q r R - 1 ∧ a ≤ xPrime p q r Q - 1 := by
  obtain ⟨hl_nn, hl_le, _, haR, _⟩ :=
    memM_dvd_r_props hp htp ht_cop hp2q hpqr hq_mod hrt_mod hM hl_mem ⟨a * q, by ring⟩
  obtain ⟨_, haQ⟩ := memM_dvd_q_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hM hl_mem ⟨a * r, by ring⟩
  have hqr_nn : (0 : ℤ) ≤ (q : ℤ) + r := by positivity
  have hqr_pos : (0 : ℤ) < (q : ℤ) * r := by nlinarith
  have hl_lt : a * ((q : ℤ) * r) < p * ((q : ℤ) * r) := by
    linarith only [hl_le, (phiTriple_bounds hp hp2q hpqr).2.2, hqr_nn]
  have ha0 : 0 ≤ a := by
    nlinarith only [hl_nn, hqr_pos, show a * (q : ℤ) * r = a * (q * r) by ring]
  have hap : a < p := by nlinarith only [hl_lt, hqr_pos]
  have hx_l : xCoord p q r (a * q * r) = a := by
    simpa using (coords_of_xy hp hp2q hpqr hq_mod hrt_mod ha0 hap le_rfl (by nlinarith)).1
  rw [hx_l] at haR haQ; rw [xPrime_def, xPrime_def]; exact ⟨ha0, by omega, by omega⟩

/-- Existence of the integer multiplier $a$ in Case 1 (`main.tex:630-633`). -/
theorem exists_mul_qr_of_case1 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M l : ℤ} (hM : memM p q r Q R M)
    (hl_mem : l ∈ subRange p M) (hdl_r : (r : ℤ) ∣ l) (hdl_q : (q : ℤ) ∣ l) :
    ∃ a : ℤ, l = a * q * r ∧ 0 ≤ a ∧ a ≤ xPrime p q r R - 1 ∧ a ≤ xPrime p q r Q - 1 := by
  have hdvd_qr : ((q * r : ℕ) : ℤ) ∣ l := by
    rw [Int.natCast_dvd] at hdl_q hdl_r ⊢
    exact (coprime_qr_of_hyp hrt_mod).mul_dvd_of_dvd_of_dvd hdl_q hdl_r
  obtain ⟨a, ha⟩ := hdvd_qr; have hl_eq : l = a * q * r := by push_cast at ha; linarith
  exact ⟨a, hl_eq, case1_constraints hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM (hl_eq ▸ hl_mem)⟩

private theorem case1_aqr_props {p t q r : ℕ} (hp : 3 ≤ p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) {a : ℤ} (ha0 : 0 ≤ a)
    (ha_le : a ≤ (p : ℤ) - 2) :
    a * (q : ℤ) * r ≤ phiTriple p q r ∧ a * q * r + (p - a - 1) ≤ phiTriple p q r ∧
      xCoord p q r (a * q * r) = a ∧ yCoord p q r (a * q * r) = 0 ∧ chi p q r (a * q * r) = 1 := by
  have hmul := mul_le_mul_of_nonneg_right ha_le (by positivity : (0 : ℤ) ≤ (q : ℤ) * r)
  have hb := (phiTriple_bounds hp hp2q hpqr).2.1
  refine ⟨by linarith, by nlinarith, ?_⟩
  simpa using coords_of_xy hp hp2q hpqr hq_mod hrt_mod ha0 (by omega) le_rfl (by nlinarith)

/-- **Lemma 11**, equation `(7.4)` (`main.tex:649-668`): $\chi(aqr + i) = 1 \iff -a \le i \le 0$. -/
theorem chi_case1_add_eq_one_iff {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {a i : ℤ} (ha0 : 0 ≤ a) (ha_le : a ≤ (p : ℤ) - 2) (hi_lo : -(p : ℤ) < i) (hi_hi : i < p) :
    chi p q r (a * q * r + i) = 1 ↔ -a ≤ i ∧ i ≤ 0 := by
  obtain ⟨hl_phi, _, hx_l, hy_l, hchi_l⟩ := case1_aqr_props hp hp2q hpqr hq_mod hrt_mod ha0 ha_le
  rw [chi_add_eq_one_iff_of_dvd_r_chi_one hp ht2 htp hp2q hpqr hq_mod hrt_mod
    ⟨a * q, by ring⟩ (by positivity) hl_phi hchi_l hi_lo hi_hi, hx_l, hy_l]
  have hv0 : (0 : ℤ) ≤ vtaParam p q := (by positivity); have htz : (2 : ℤ) ≤ t := Int.ofNat_le.2 ht2
  have hno_y : ¬ (q : ℤ) ≤ 0 - vtaParam p q * i := by
    nlinarith only [q_eq_vta hp htp hq_mod, hi_lo, hv0, htz]
  tauto

/-- **Lemma 11**, equation `(7.7)` (`main.tex:675-700`). -/
theorem chi_case1_add_R_add_eq_one_iff {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R a i : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) (ha0 : 0 ≤ a) (haR : a ≤ xPrime p q r R - 1)
    (hi_lo : -(p : ℤ) < i) (hi_hi : i < p) :
    chi p q r (a * q * r + R + i) = 1 ↔ -a - xCoord p q r R ≤ i ∧ i ≤ -xCoord p q r R - 1 := by
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have ha_lt : a + xCoord p q r R < p := by rw [xPrime_def] at haR; omega
  obtain ⟨hl_phi, _, hx, hy, hc⟩ := case1_aqr_props hp hp2q hpqr hq_mod hrt_mod ha0 (by omega)
  rw [chi_add_R_add_eq_one_iff_of_lt hp ht2 htp hp2q hpqr hq_mod hrt_mod hR (by positivity) hl_phi
    ⟨a * q, by ring⟩ hc (by rwa [hx]) (by rw [hy, zero_add]; exact yCoord_lt p (by nlinarith) r R)
    hi_lo hi_hi, hx, hy, zero_add,
    (yCoord_R_shift_ge_iff hp ht2 htp hp2q hq_mod hrt_mod hR (b := 0) (i := i)).1]; omega

/-- **Lemma 11**, equation `(7.9)` (`main.tex:707-727`): $\chi(aqr + Q + i) = 0$ for $|i| < p$. -/
theorem chi_case1_add_Q_add_eq_zero {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q a i : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (ha0 : 0 ≤ a) (haQ : a ≤ xPrime p q r Q - 1)
    (hi_lo : -(p : ℤ) < i) (hi_hi : i < p) : chi p q r (a * q * r + Q + i) = 0 := by
  simpa using chi_add_Q_S_eq_zero hp htp hp2q hpqr hq_mod hrt_mod hQ (Or.inl rfl) ha0
    (by rw [xPrime_def] at haQ; omega) (j := 0) le_rfl (by omega) hi_lo (by omega)

/-- **Lemma 11**, equation `(7.12)` (`main.tex:729-742`): $\chi(aqr + Q + R + i) = 0$. -/
theorem chi_case1_add_Q_add_R_add_eq_zero {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R a i : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (haQ : a ≤ xPrime p q r Q - 1) (hi_lo : -(p : ℤ) < i) (hi_hi : i < p) :
    chi p q r (a * q * r + Q + R + i) = 0 := by
  simpa using chi_add_Q_S_eq_zero hp htp hp2q hpqr hq_mod hrt_mod hQ (Or.inr hR) ha0
    (by rw [xPrime_def] at haQ; omega) (j := 0) le_rfl (by omega) hi_lo (by omega)
private theorem shiftSum_case1_formula {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R a k : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (haR : a ≤ xPrime p q r R - 1) (haQ : a ≤ xPrime p q r Q - 1)
    (hk0 : 0 ≤ k) (hkp : k < p) : shiftSum p q r Q R (a * q * r + k) =
      max 0 (min k 0 - max (k - p + 1) (-a) + 1) -
        max 0 (min k (-xCoord p q r R - 1) - max (k - p + 1) (-a - xCoord p q r R) + 1) := by
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have ha_le : a ≤ (p : ℤ) - 2 := by rw [xPrime_def] at haR; omega
  rw [shiftSum_eq_sub_of_Q_zero
    (fun i _ _ ↦ chi_case1_add_Q_add_eq_zero hp htp hp2q hpqr hq_mod hrt_mod hQ ha0 haQ
      (by omega) (by omega))
    (fun i _ _ ↦ chi_case1_add_Q_add_R_add_eq_zero hp htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 haQ
      (by omega) (by omega)),
    sum_Icc_zero_one_iff (fun _ ↦ chi_zero_or_one p q r _) fun i _ _ ↦
      chi_case1_add_eq_one_iff hp ht2 htp hp2q hpqr hq_mod hrt_mod ha0 ha_le (by omega) (by omega),
    sum_Icc_zero_one_iff (fun _ ↦ chi_zero_or_one p q r _) fun i _ _ ↦
      chi_case1_add_R_add_eq_one_iff hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 haR
        (by omega) (by omega)]

/-- **Lemma 11**, equation `(7.2)` (`main.tex:635-637`). -/
theorem shiftSum_le_of_case1 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M a : ℤ} (hM : memM p q r Q R M)
    (hl_mem : a * q * r ∈ subRange p M) :
    shiftSum p q r Q R M ≤ min a (xCoord p q r R) + 1 := by
  obtain ⟨ha0, haR, haQ⟩ := case1_constraints hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM hl_mem
  obtain ⟨hQ, hR, _⟩ := (memM_iff p q r Q R M).1 hM
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR; rw [mem_subRange] at hl_mem
  rw [show M = a * (q : ℤ) * r + (M - a * q * r) by ring, shiftSum_case1_formula hp ht2 htp hp2q
    hpqr hq_mod hrt_mod hQ hR ha0 haR haQ (by omega) (by omega)]; omega

/-- **Lemma 11**, attainment in `(7.2)` (`main.tex:638-639`, `744-746`). -/
theorem exists_memM_case1_eq {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R a : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (haR : a ≤ xPrime p q r R - 1) (haQ : a ≤ xPrime p q r Q - 1) :
    memM p q r Q R (a * q * r + p - a - 1) ∧ a * q * r ∈ subRange p (a * q * r + p - a - 1) ∧
      shiftSum p q r Q R (a * q * r + p - a - 1) = min a (xCoord p q r R) + 1 := by
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR
  have ha_add_lt : a + xCoord p q r R < p := by rw [xPrime_def] at haR; omega
  obtain ⟨hl_phi, hM_phi, hx_l, hy_l, hchi_l⟩ :=
    case1_aqr_props hp hp2q hpqr hq_mod hrt_mod ha0 (by omega)
  have hl_mem : a * (q : ℤ) * r ∈ subRange p (a * q * r + (p - a - 1)) :=
    mem_subRange.2 ⟨by omega, by omega⟩
  have hchi_lR := (chi_add_R_eq_zero_iff hp htp hp2q hpqr hq_mod hrt_mod hR (by positivity)
    hl_phi ⟨a * q, by ring⟩ hchi_l).2
    ⟨by rwa [hx_l], by rw [hy_l, zero_add]; exact yCoord_lt p (by nlinarith) r R⟩
  have hchi_lQ : chi p q r (a * q * r + Q) = 0 := by
    simpa using chi_case1_add_Q_add_eq_zero hp htp hp2q hpqr hq_mod hrt_mod hQ ha0 haQ
      (i := 0) (by omega) (by omega)
  have hmemM := memM_of_subRange hp ht2 htp hp2q hrt_mod hQ hR hM_phi hl_mem
    ⟨a * q, by ring⟩ hchi_l hchi_lR hl_mem ⟨a * r, by ring⟩ hchi_l hchi_lQ
  have hsum : shiftSum p q r Q R (a * q * r + (p - a - 1)) = min a (xCoord p q r R) + 1 := by
    rw [shiftSum_case1_formula hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 haR haQ
      (by omega) (by omega)]; omega
  rw [show a * (q : ℤ) * r + p - a - 1 = a * q * r + (p - a - 1) by ring]
  exact ⟨hmemM, hl_mem, hsum⟩

/-- **Lemma 11**, upper bound in `(7.3)` (`main.tex:639-641`). -/
theorem shiftSum_le_case1_max {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M : ℤ} (hM : memM p q r Q R M)
    (hcase1 : ∃ l ∈ subRange p M, (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l) :
    shiftSum p q r Q R M ≤ min (xCoord p q r R + 1) (min (xPrime p q r R) (xPrime p q r Q)) := by
  obtain ⟨l, hl_mem, hdl_r, hdl_q⟩ := hcase1
  obtain ⟨a, rfl, ha0, haR, haQ⟩ :=
    exists_mul_qr_of_case1 hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM hl_mem hdl_r hdl_q
  have hle := shiftSum_le_of_case1 hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM hl_mem; omega

/-- **Lemma 11**, attainment in `(7.3)` (`main.tex:639-641`). -/
theorem exists_memM_case1_max {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    ∃ M l : ℤ, memM p q r Q R M ∧ l ∈ subRange p M ∧ (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l ∧
      shiftSum p q r Q R M = min (xCoord p q r R + 1) (min (xPrime p q r R) (xPrime p q r Q)) := by
  have hx'R := xPrime_R_bounds hp hq_mod hrt_mod hR
  have hx'Q := xPrime_Q_bounds hp htp hq_mod hrt_mod hQ
  set a₀ := min (xPrime p q r R - 1) (xPrime p q r Q - 1)
  obtain ⟨hmemM, hl_mem, hsum⟩ := exists_memM_case1_eq hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
    (a := a₀) (by omega) (min_le_left _ _) (min_le_right _ _)
  exact ⟨a₀ * q * r + p - a₀ - 1, a₀ * q * r, hmemM, hl_mem, ⟨a₀ * q, by ring⟩, ⟨a₀ * r, by ring⟩,
    by rw [hsum]; omega⟩

/-- **Lemma 11**, equation `(7.3)` (`main.tex:639-641`). -/
theorem case1_max {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ))
    (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    IsGreatest {s : ℤ | ∃ M : ℤ, memM p q r Q R M ∧
      (∃ l ∈ subRange p M, (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l) ∧ shiftSum p q r Q R M = s}
      (min (xCoord p q r R + 1) (min (xPrime p q r R) (xPrime p q r Q))) := by
  obtain ⟨M, l, hM, hl, hdr, hdq, hsum⟩ :=
    exists_memM_case1_max hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR
  exact ⟨⟨M, hM, ⟨l, hl, hdr, hdq⟩, hsum⟩, fun s ⟨M', hM', hc, h⟩ ↦
    h ▸ shiftSum_le_case1_max hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM' hc⟩
end Case1Lemma11

section Case2Lemma12
private theorem case2_ediv_r_eq {p t q : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hq_mod : q ≡ t [MOD p]) (a b : ℤ) :
    a * (q : ℤ) + (vtaParam p q * b + t) * p = (a + b) * q + ((p : ℤ) - b) * t := by
  linear_combination -b * q_eq_vta hp htp hq_mod
private theorem case2_l_props {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {a b : ℤ} (ha0 : 0 ≤ a) (hb0 : 0 < b) (hab_le : a + b ≤ (p : ℤ) - 2) :
    let l := a * q * r + (vtaParam p q * b + t) * p * r
    xCoord p q r l = a ∧ yCoord p q r l = vtaParam p q * b + t ∧ chi p q r l = 1 ∧
      0 ≤ l ∧ l ≤ phiTriple p q r := by
  obtain ⟨_, _, hpz, htpz, ht0, hp2qz, _, _⟩ := zhyp hp htp hp2q hpqr
  have hq_eq := q_eq_vta hp htp hq_mod
  have hv_ge : (p : ℤ) ≤ vtaParam p q := Int.ofNat_le.2 (p_le_vtaParam hp htp hq_mod hp2q)
  have htz : (2 : ℤ) ≤ t := Int.ofNat_le.2 ht2; have hb_le : b ≤ (p : ℤ) - 1 := by omega
  have hy_nn : 0 ≤ vtaParam p q * b + (t : ℤ) := by nlinarith only [hb0, hv_ge, htz, hpz]
  have hy_lt : vtaParam p q * b + (t : ℤ) < q := by nlinarith only [hq_eq, hv_ge, hb_le, hpz]
  obtain ⟨hx, hy, hc⟩ := coords_of_xy hp hp2q hpqr hq_mod hrt_mod ha0 (by omega) hy_nn hy_lt
  have hpb_t : ((p : ℤ) - b) * t ≤ ((p : ℤ) - 1) ^ 2 := by nlinarith only [hb0, htpz, ht0, hpz]
  have hk_le : a * (q : ℤ) + (vtaParam p q * b + t) * p ≤ ((p : ℤ) - 1) * (q - 1) - 1 := by
    nlinarith only [case2_ediv_r_eq hp htp hq_mod a b, hab_le, hpb_t, hp2qz, hpz]
  have hmul := mul_le_mul_of_nonneg_right hk_le (by positivity : (0 : ℤ) ≤ r)
  exact ⟨hx, hy, hc,
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg hy_nn (by positivity)) (by positivity)),
    by linarith [(phiTriple_bounds hp hp2q hpqr).1,
      show (a * (q : ℤ) + (vtaParam p q * b + t) * p) * r =
        a * q * r + (vtaParam p q * b + t) * p * r by ring]⟩

/-- **Lemma 12**, equations `(8.1)–(8.4)`, `(8.10)`, `(8.12)` (`main.tex:757-846`). -/
theorem case2_decomp_and_constraints {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M l l' : ℤ} (hM : memM p q r Q R M)
    (hl_mem : l ∈ subRange p M) (hl'_mem : l' ∈ subRange p M) (hne : l' ≠ l)
    (hdl_r : (r : ℤ) ∣ l) (hdl'_q : (q : ℤ) ∣ l') :
    let a := xCoord p q r l; let b := (p : ℤ) - (l - l')
    l' < l ∧ 0 ≤ a ∧ 0 < b ∧ a + b < p ∧ l = a * q * r + (vtaParam p q * b + t) * p * r ∧
      fWeight p q r l = l / r ∧ xCoord p q r l' = a + b ∧
      a + xCoord p q r R < p ∧ b < xCoord p q r R ∧ a + b + xCoord p q r Q < p := by
  obtain ⟨_, hl_le, hchi_l, haR, hy_sum_lt⟩ :=
    memM_dvd_r_props hp htp ht_cop hp2q hpqr hq_mod hrt_mod hM hl_mem hdl_r
  obtain ⟨hchi_l', habQ⟩ := memM_dvd_q_props hp ht2 htp hp2q hpqr hq_mod hrt_mod hM hl'_mem hdl'_q
  obtain ⟨_, hR, _⟩ := (memM_iff p q r Q R M).1 hM
  obtain ⟨hq0, _, hpz, _, _, hp2qz, _, hr0z⟩ := zhyp hp htp hp2q hpqr
  have hl'_lt_l : l' < l := by
    by_contra hge; have hgt := lt_of_le_of_ne (not_lt.1 hge) hne.symm
    rw [mem_subRange] at hl_mem hl'_mem
    have h0 := chi_add_pos_eq_zero_of_dvd_r hp htp hp2q (by nlinarith) hq_mod hrt_mod hdl_r hl_le
      (i := l' - l) (by omega) (by omega); rw [show l + (l' - l) = l' by ring] at h0; omega
  set a := xCoord p q r l; set b := (p : ℤ) - (l - l'); have hq_eq := q_eq_vta hp htp hq_mod
  have ha0 : 0 ≤ a := xCoord_nonneg (p := p) (by omega) q r l
  have hb0 : 0 < b := (by rw [mem_subRange] at hl_mem hl'_mem; dsimp [b]; omega)
  have hbp : b < p := (by dsimp [b]; omega); have htz : (2 : ℤ) ≤ t := Int.ofNat_le.2 ht2
  have hy_l' : yCoord p q r l' = 0 := by
    obtain ⟨m, rfl⟩ := hdl'_q; rw [mul_comm]; exact yCoord_mul_left p q r m
  have hv_ge : (p : ℤ) ≤ vtaParam p q := Int.ofNat_le.2 (p_le_vtaParam hp htp hq_mod hp2q)
  have hy_l : yCoord p q r l = vtaParam p q * b + t := by
    rw [show l = l' + (p - b) by dsimp [b]; ring,
      yCoord_add_shift hp htp hp2q hq_mod hrt_mod l' (p - b), hy_l']
    have hb_le : b ≤ (p : ℤ) - 1 := by omega
    exact leastResidue_eq_of_modEq (Int.modEq_iff_dvd.2 ⟨-1, by linear_combination hq_eq⟩)
      (by nlinarith only [hb0, hv_ge, htz, hpz]) (by nlinarith only [hq_eq, hv_ge, hb_le, hpz])
  have hz_l : zCoord p q r l = 0 := by
    obtain ⟨m, rfl⟩ := hdl_r; rw [mul_comm]; exact zCoord_mul_left p q r m
  have hl_eq : l = a * q * r + (vtaParam p q * b + t) * p * r := by
    have hdec := crt_decomp (coprime_pq_of_hyp ht_cop hq_mod)
      (coprime_qr_of_hyp hrt_mod) (coprime_rp_of_hyp hrt_mod) l
    rw [hy_l, hz_l, (chi_eq_one_iff p q r l).1 hchi_l] at hdec; dsimp [a]; linarith
  have hl_ediv : l / r = a * q + (vtaParam p q * b + t) * p := by
    rw [show l = (a * q + (vtaParam p q * b + t) * p) * r by rw [hl_eq]; ring,
      Int.mul_ediv_cancel _ hr0z.ne']
  have hab_lt : a + b < p := by
    have hqz : (0 : ℤ) < q := Int.ofNat_lt.2 hq0
    have hl_lt : l < (p : ℤ) * q * r := by
      linarith only [hl_le, (phiTriple_bounds hp hp2q hpqr).2.2, hpz, hp2qz, hr0z]
    have hk_lt : l / r < (p : ℤ) * q := by nlinarith only [hl_lt, Int.ediv_mul_cancel hdl_r, hr0z]
    have hpb_pos : 0 < ((p : ℤ) - b) * t := by nlinarith only [hbp, htz]
    nlinarith only [hl_ediv, case2_ediv_r_eq hp htp hq_mod a b, hk_lt, hpb_pos, hqz]
  have hx_l' : xCoord p q r l' = a + b := by
    rw [show l' = l + (-(p : ℤ) + b) by dsimp [b]; ring, xCoord_add_shift hp hq_mod hrt_mod]
    exact leastResidue_eq_of_modEq (Int.modEq_iff_dvd.2 ⟨-1, by dsimp [a]; ring⟩) (by omega) hab_lt
  rw [hy_l] at hy_sum_lt; rw [hx_l'] at habQ
  have hbR : b < xCoord p q r R := by
    nlinarith only [hy_sum_lt, xCoord_R_mul_vta_add_yCoord_R hp htp hp2q hq_mod hrt_mod hR,
      etaSigned_lt_t hp ht2 htp ht_cop R, hv_ge, hpz]
  exact ⟨hl'_lt_l, ha0, hb0, hab_lt, hl_eq, by rw [fWeight_def, hy_l, hl_ediv],
    hx_l', haR, hbR, habQ⟩

/-- **Lemma 12**, equation `(8.5)` (`main.tex:782-797`). -/
theorem chi_case2_add_eq_one_iff {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {a b i : ℤ} (ha0 : 0 ≤ a) (hb0 : 0 < b) (hab_le : a + b ≤ (p : ℤ) - 2)
    (hi_lo : -(p : ℤ) < i) (hi_hi : i < b) :
    chi p q r (a * q * r + (vtaParam p q * b + t) * p * r + i) = 1 ↔
      (-(p : ℤ) < i ∧ i ≤ -(p : ℤ) + b) ∨ (-a ≤ i ∧ i ≤ 0) := by
  obtain ⟨hx_l, hy_l, hchi_l, hl_nn, hl_phi⟩ :=
    case2_l_props hp ht2 htp hp2q hpqr hq_mod hrt_mod ha0 hb0 hab_le
  rw [chi_add_eq_one_iff_of_dvd_r_chi_one hp ht2 htp hp2q hpqr hq_mod hrt_mod
    ⟨a * q + (vtaParam p q * b + t) * p, by ring⟩ hl_nn hl_phi hchi_l hi_lo (by omega), hx_l, hy_l]
  have hq_eq := q_eq_vta hp htp hq_mod; have hpz : (3 : ℤ) ≤ p := Int.ofNat_le.2 hp
  have hv_ge : (p : ℤ) ≤ vtaParam p q := Int.ofNat_le.2 (p_le_vtaParam hp htp hq_mod hp2q)
  have hy_iff : (q : ℤ) ≤ vtaParam p q * b + t - vtaParam p q * i ↔ i ≤ -(p : ℤ) + b :=
    ⟨fun hge ↦ by by_contra hgt; have hbi : b - i ≤ (p : ℤ) - 1 := by omega
                  nlinarith only [hge, hq_eq, hbi, hv_ge, hpz],
     fun hle ↦ by have hbi : (p : ℤ) ≤ b - i := by omega
                  nlinarith only [hq_eq, hbi, hv_ge, hpz]⟩
  rw [hy_iff]; omega

/-- **Lemma 12**, equation `(8.11)` (`main.tex:820-841`). -/
theorem chi_case2_add_R_add_eq_one_iff {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {R a b i : ℤ} (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) (ha0 : 0 ≤ a) (hb0 : 0 < b)
    (hab_le : a + b ≤ (p : ℤ) - 2) (haR : a + xCoord p q r R < p) (hbR : b < xCoord p q r R)
    (hi_lo : -(p : ℤ) < i) (hi_hi : i < b) :
    chi p q r (a * q * r + (vtaParam p q * b + t) * p * r + R + i) = 1 ↔
      -xCoord p q r R - a ≤ i ∧ i ≤ -xCoord p q r R + b := by
  obtain ⟨hx, hy, hc, hl_nn, hl_phi⟩ :=
    case2_l_props hp ht2 htp hp2q hpqr hq_mod hrt_mod ha0 hb0 hab_le
  have hy_lt : yCoord p q r (a * q * r + (vtaParam p q * b + t) * p * r) + yCoord p q r R < q := by
    rw [hy]; refine not_le.1 fun hge ↦ ?_
    have h0 := (yCoord_R_shift_ge_iff hp ht2 htp hp2q hq_mod hrt_mod hR (b := b) (i := 0)).2.1
      (by simpa using hge); omega
  rw [chi_add_R_add_eq_one_iff_of_lt hp ht2 htp hp2q hpqr hq_mod hrt_mod hR hl_nn hl_phi
    ⟨a * q + (vtaParam p q * b + t) * p, by ring⟩ hc (by rwa [hx]) hy_lt hi_lo (by omega),
    hx, hy, (yCoord_R_shift_ge_iff hp ht2 htp hp2q hq_mod hrt_mod hR (b := b) (i := i)).2]; omega

private theorem chi_case2_Q_S {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1) (hp2q : p ^ 2 < q)
    (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q S a b i : ℤ}
    (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hS : S = 0 ∨ S = (r : ℤ) ∨ S = -(r : ℤ))
    (ha0 : 0 ≤ a) (hb0 : 0 < b) (habQ : a + b + xCoord p q r Q < p)
    (hi_lo : -(p : ℤ) < i) (hi_hi : i < b) :
    chi p q r (a * q * r + (vtaParam p q * b + t) * p * r + Q + S + i) = 0 := by
  have hxQ_bd := xCoord_Q_bounds hp htp hq_mod hrt_mod hQ
  rw [show a * (q : ℤ) * r + (vtaParam p q * b + t) * p * r = ((a + b) * q + ((p : ℤ) - b) * t) * r
    by linear_combination (r : ℤ) * case2_ediv_r_eq hp htp hq_mod a b]
  exact chi_add_Q_S_eq_zero hp htp hp2q hpqr hq_mod hrt_mod hQ hS
    (by omega) habQ (by omega) (by omega) hi_lo (by omega)

/-- **Lemma 12**, equation `(8.13)` (`main.tex:848-860`): $\chi(l + Q + i) = 0$ for $-p < i < b$. -/
theorem chi_case2_add_Q_add_eq_zero {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q a b i : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (ha0 : 0 ≤ a) (hb0 : 0 < b)
    (habQ : a + b + xCoord p q r Q < p) (hi_lo : -(p : ℤ) < i) (hi_hi : i < b) :
    chi p q r (a * q * r + (vtaParam p q * b + t) * p * r + Q + i) = 0 := by
  simpa using chi_case2_Q_S hp htp hp2q hpqr hq_mod hrt_mod hQ (Or.inl rfl) ha0 hb0 habQ hi_lo hi_hi

/-- **Lemma 12**, equation `(8.14)` (`main.tex:862-871`). -/
theorem chi_case2_add_Q_add_R_add_eq_zero {p t q r : ℕ} (hp : 3 ≤ p) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R a b i : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (hb0 : 0 < b) (habQ : a + b + xCoord p q r Q < p)
    (hi_lo : -(p : ℤ) < i) (hi_hi : i < b) :
    chi p q r (a * q * r + (vtaParam p q * b + t) * p * r + Q + R + i) = 0 :=
  chi_case2_Q_S hp htp hp2q hpqr hq_mod hrt_mod hQ (Or.inr hR) ha0 hb0 habQ hi_lo hi_hi
private theorem shiftSum_case2_formula {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q])
    {Q R a b k : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ)) (hR : R = (r : ℤ) ∨ R = -(r : ℤ))
    (ha0 : 0 ≤ a) (hb0 : 0 < b) (haR : a + xCoord p q r R < p) (hbR : b < xCoord p q r R)
    (habQ : a + b + xCoord p q r Q < p) (hk0 : 0 ≤ k) (hkb : k < b) :
    let l := a * q * r + (vtaParam p q * b + t) * p * r
    shiftSum p q r Q R (l + k) =
      max 0 (min k (-(p : ℤ) + b) - max (k - p + 1) (-(p : ℤ) + 1) + 1) +
        max 0 (min k 0 - max (k - p + 1) (-a) + 1) -
        max 0 (min k (-xCoord p q r R + b) - max (k - p + 1) (-xCoord p q r R - a) + 1) := by
  have hxQ_bd := xCoord_Q_bounds hp htp hq_mod hrt_mod hQ
  have hab_le : a + b ≤ (p : ℤ) - 2 := by omega
  dsimp only; rw [shiftSum_eq_sub_of_Q_zero
    (fun i _ _ ↦ chi_case2_add_Q_add_eq_zero hp htp hp2q hpqr hq_mod hrt_mod hQ ha0 hb0 habQ
      (by omega) (by omega))
    (fun i _ _ ↦ chi_case2_add_Q_add_R_add_eq_zero hp htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 hb0
      habQ (by omega) (by omega)),
    sum_Icc_zero_one_or (A₁ := -(p : ℤ) + 1) (B₁ := -(p : ℤ) + b) (A₂ := -a) (B₂ := 0)
      (by omega) (fun _ ↦ chi_zero_or_one p q r _) fun i _ _ ↦ by
      rw [chi_case2_add_eq_one_iff hp ht2 htp hp2q hpqr hq_mod hrt_mod ha0 hb0 hab_le
        (by omega) (by omega)]; omega,
    sum_Icc_zero_one_iff (fun _ ↦ chi_zero_or_one p q r _) fun i _ _ ↦
      chi_case2_add_R_add_eq_one_iff hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 hb0 hab_le haR hbR
        (by omega) (by omega)]
private theorem exists_memM_case2_of_constraints {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R a b : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ))
    (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) (ha0 : 0 ≤ a) (hb0 : 0 < b)
    (haR : a + xCoord p q r R < p) (hbR : b < xCoord p q r R) (habQ : a + b + xCoord p q r Q < p) :
    let l := a * q * r + (vtaParam p q * b + t) * p * r; let l' := l - p + b
    memM p q r Q R l ∧ l ∈ subRange p l ∧ l' ∈ subRange p l ∧ l' ≠ l ∧
      (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l' ∧ shiftSum p q r Q R l = 0 := by
  set l := a * (q : ℤ) * r + (vtaParam p q * b + t) * p * r; set l' := l - (p : ℤ) + b
  have hxQ_bd := xCoord_Q_bounds hp htp hq_mod hrt_mod hQ
  have hab_le : a + b ≤ (p : ℤ) - 2 := by omega
  obtain ⟨_, _, hchi_l, _, hl_phi⟩ :=
    case2_l_props hp ht2 htp hp2q hpqr hq_mod hrt_mod ha0 hb0 hab_le
  have hl_mem : l ∈ subRange p l := mem_subRange.2 ⟨by omega, le_rfl⟩
  have hl'_mem : l' ∈ subRange p l := mem_subRange.2 ⟨by dsimp [l']; omega, by dsimp [l']; omega⟩
  have hdl_r : (r : ℤ) ∣ l := ⟨a * q + (vtaParam p q * b + t) * p, by dsimp [l]; ring⟩
  have hdl'_q : (q : ℤ) ∣ l' := by
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 (by exact_mod_cast hrt_mod.symm :
      (1 : ℤ) ≡ (r : ℤ) * t [ZMOD (p * q : ℕ)])
    refine ⟨(a + b) * r + ((p : ℤ) - b) * c * p, ?_⟩
    push_cast at hc; dsimp [l', l]
    linear_combination -b * (r : ℤ) * q_eq_vta hp htp hq_mod + ((p : ℤ) - b) * hc
  have hchi_l' : chi p q r l' = 1 := by
    have h1 := (chi_case2_add_eq_one_iff hp ht2 htp hp2q hpqr hq_mod hrt_mod ha0 hb0 hab_le
      (i := -(p : ℤ) + b) (by omega) (by omega)).2 (Or.inl ⟨by omega, le_rfl⟩)
    rwa [show l + (-(p : ℤ) + b) = l' by dsimp [l']; ring] at h1
  have hchi_lR : chi p q r (l + R) = 0 := by
    refine (chi_zero_or_one p q r (l + R)).resolve_right fun h1 ↦ ?_
    have hb_res := (chi_case2_add_R_add_eq_one_iff hp ht2 htp hp2q hpqr hq_mod hrt_mod hR ha0 hb0
      hab_le haR hbR (i := 0) (by omega) hb0).1 (by rwa [add_zero])
    omega
  have hchi_l'Q : chi p q r (l' + Q) = 0 := by
    have h0 := chi_case2_add_Q_add_eq_zero hp htp hp2q hpqr hq_mod hrt_mod hQ ha0 hb0 habQ
      (i := -(p : ℤ) + b) (by omega) (by omega)
    rwa [show l + Q + (-(p : ℤ) + b) = l' + Q by dsimp [l']; ring] at h0
  have hmemM := memM_of_subRange hp ht2 htp hp2q hrt_mod hQ hR hl_phi hl_mem hdl_r hchi_l hchi_lR
    hl'_mem hdl'_q hchi_l' hchi_l'Q
  have hsum : shiftSum p q r Q R l = 0 := by
    have hf := shiftSum_case2_formula hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 hb0 haR hbR
      habQ (k := 0) le_rfl hb0
    dsimp only at hf; rw [add_zero] at hf; rw [hf]; omega
  exact ⟨hmemM, hl_mem, hl'_mem, by dsimp [l']; omega, hdl_r, hdl'_q, hsum⟩

/-- **Lemma 12**, upper bound (`main.tex:753`): $S(Q, R; M) \le 0$ in Case 2. -/
theorem shiftSum_le_zero_of_case2 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M : ℤ} (hM : memM p q r Q R M)
    (hcase2 : ∃ l ∈ subRange p M, ∃ l' ∈ subRange p M, l' ≠ l ∧ (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l') :
    shiftSum p q r Q R M ≤ 0 := by
  obtain ⟨l, hl_mem, l', hl'_mem, hne, hdl_r, hdl'_q⟩ := hcase2
  obtain ⟨_, ha0, hb0, _, hl_eq, _, _, haR, hbR, habQ⟩ :=
    case2_decomp_and_constraints hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM hl_mem hl'_mem hne
      hdl_r hdl'_q
  obtain ⟨hQ, hR, _⟩ := (memM_iff p q r Q R M).1 hM
  set a := xCoord p q r l; set b := (p : ℤ) - (l - l'); rw [mem_subRange] at hl_mem hl'_mem
  rw [show M = (a * q * r + (vtaParam p q * b + t) * p * r) + (M - l) by rw [← hl_eq]; ring,
    shiftSum_case2_formula hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 hb0 haR hbR habQ
      (by omega) (by dsimp [b]; omega)]; omega

/-- **Lemma 12** (`main.tex:873-875`): in Case 2, $M' = l$ belongs to Case 2 with
$S(Q, R; l) = 0$. -/
theorem memM_and_shiftSum_eq_zero_at_l_of_case2 {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t)
    (htp : t ≤ p - 1) (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r)
    (hq_mod : q ≡ t [MOD p]) (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R M l l' : ℤ}
    (hM : memM p q r Q R M) (hl_mem : l ∈ subRange p M) (hl'_mem : l' ∈ subRange p M)
    (hne : l' ≠ l) (hdl_r : (r : ℤ) ∣ l) (hdl'_q : (q : ℤ) ∣ l') :
    memM p q r Q R l ∧ l ∈ subRange p l ∧ l' ∈ subRange p l ∧ shiftSum p q r Q R l = 0 := by
  obtain ⟨_, ha0, hb0, _, hl_eq, _, _, haR, hbR, habQ⟩ :=
    case2_decomp_and_constraints hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM hl_mem hl'_mem hne
      hdl_r hdl'_q
  obtain ⟨hQ, hR, _⟩ := (memM_iff p q r Q R M).1 hM
  set a := xCoord p q r l; set b := (p : ℤ) - (l - l')
  obtain ⟨hmem_l, hl_in, hl'_in, _, _, _, hsum0⟩ :=
    exists_memM_case2_of_constraints hp ht2 htp hp2q hpqr hq_mod hrt_mod hQ hR ha0 hb0 haR hbR habQ
  rw [← hl_eq] at hmem_l hl_in hl'_in hsum0
  rw [show l - (p : ℤ) + b = l' by dsimp [b]; ring] at hl'_in
  exact ⟨hmem_l, hl_in, hl'_in, hsum0⟩

/-- Case 2 is nonempty for fixed $(Q, R) \in \{\pm q\} \times \{\pm r\}$ iff $x_R \ge 2$ and
$x'_Q \ge 2$. -/
theorem case2_nonempty_iff {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ))
    (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) :
    (∃ M : ℤ, memM p q r Q R M ∧
      ∃ l ∈ subRange p M, ∃ l' ∈ subRange p M, l' ≠ l ∧ (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l') ↔
      2 ≤ xCoord p q r R ∧ 2 ≤ xPrime p q r Q :=
  ⟨fun ⟨_, hM, _, hl, _, hl', hne, hr, hq⟩ ↦ by
    obtain ⟨_, ha0, hb0, _, _, _, _, _, hbR, habQ⟩ :=
      case2_decomp_and_constraints hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM hl hl' hne hr hq
    rw [xPrime_def]; omega,
   fun ⟨hxR2, hx'Q2⟩ ↦ by
    have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR; rw [xPrime_def] at hx'Q2
    obtain ⟨hmemM, hl, hl', hne, hr, hq, _⟩ := exists_memM_case2_of_constraints hp ht2 htp hp2q
      hpqr hq_mod hrt_mod hQ hR (a := 0) (b := 1) le_rfl zero_lt_one
      (by omega) (by omega) (by omega)
    exact ⟨_, hmemM, _, hl, _, hl', hne, hr, hq⟩⟩

/-- **Lemma 12** (`main.tex:751-754`, fixed $(Q, R)$ with $x_R \ge 2$ and $x'_Q \ge 2$). -/
theorem case2_max_eq_zero {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) {Q R : ℤ} (hQ : Q = (q : ℤ) ∨ Q = -(q : ℤ))
    (hR : R = (r : ℤ) ∨ R = -(r : ℤ)) (hxR2 : 2 ≤ xCoord p q r R) (hx'Q2 : 2 ≤ xPrime p q r Q) :
    IsGreatest {s : ℤ | ∃ M : ℤ, memM p q r Q R M ∧
      (∃ l ∈ subRange p M, ∃ l' ∈ subRange p M, l' ≠ l ∧ (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l') ∧
      shiftSum p q r Q R M = s} 0 := by
  have hxR_bd := xCoord_R_bounds hp hq_mod hrt_mod hR; rw [xPrime_def] at hx'Q2
  obtain ⟨hmemM, hl, hl', hne, hr, hq, hsum⟩ := exists_memM_case2_of_constraints hp ht2 htp hp2q
    hpqr hq_mod hrt_mod hQ hR (a := 0) (b := 1) le_rfl zero_lt_one (by omega) (by omega) (by omega)
  exact ⟨⟨_, hmemM, ⟨_, hl, _, hl', hne, hr, hq⟩, hsum⟩, fun s ⟨_, hM, hc, h⟩ ↦
    h ▸ shiftSum_le_zero_of_case2 hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM hc⟩

/-- **Lemma 12** (`main.tex:751-754`, across all $(Q, R; M) \in \mathcal{M}$ in Case 2). -/
theorem case2_max_eq_zero_all {p t q r : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (ht_cop : t.Coprime p) (hp2q : p ^ 2 < q) (hpqr : p * q < r) (hq_mod : q ≡ t [MOD p])
    (hrt_mod : r * t ≡ 1 [MOD p * q]) :
    IsGreatest {s : ℤ | ∃ Q R M : ℤ, memM p q r Q R M ∧
      (∃ l ∈ subRange p M, ∃ l' ∈ subRange p M, l' ≠ l ∧ (r : ℤ) ∣ l ∧ (q : ℤ) ∣ l') ∧
      shiftSum p q r Q R M = s} 0 := by
  have hxR2 : 2 ≤ xCoord p q r r := by
    rw [xCoord_r hp hq_mod hrt_mod]; exact Int.ofNat_le.2 (two_le_sParam hp ht2 htp ht_cop)
  have hx'Q2 : 2 ≤ xPrime p q r (-(q : ℤ)) := by
    rw [xPrime_neg_q hp htp hq_mod hrt_mod]; exact Int.ofNat_le.2 ht2
  obtain ⟨⟨M, hM, hcase2, hsum⟩, _⟩ := case2_max_eq_zero hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod
    (Or.inr rfl) (Or.inl rfl) hxR2 hx'Q2
  exact ⟨⟨-(q : ℤ), (r : ℤ), M, hM, hcase2, hsum⟩, fun s ⟨Q, R, M, hM, hcase2, h⟩ ↦
    h ▸ shiftSum_le_zero_of_case2 hp ht2 htp ht_cop hp2q hpqr hq_mod hrt_mod hM hcase2⟩
end Case2Lemma12
end Papers.arxiv_2602_07727
