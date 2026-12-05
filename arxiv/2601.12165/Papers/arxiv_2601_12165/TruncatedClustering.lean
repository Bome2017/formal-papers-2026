module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.ClusteringRenewalSlices

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Clustering of the Truncated Wavefunction (`prop:exponential clustering truncated`)

Formalization of Proposition 4.6 (`FQHS_as_MPS_Arxiv.tex`, lines 1983--2020):
- `abs_truncated_cov_cylWavefnAB_le`, `abs_truncated_cov_cylWavefnAB_le_of_odd`: sharp
  `(q, γ)`-independent unnormalized covariance bound for `Ψ_{b,N}^{(AB)}` (`L1999`), plus its
  fermionic (`Odd q`) refinement with word-independent prefactor `2`.
- `prop_exponential_clustering_truncated`: Proposition 4.6 (`L1983`--`1991`, `L1999`) with the
  paper's `exp(2 π √(2 d_{AB} / 3))` factor and `(q, γ)`-independent constant.
- `prop_exponential_clustering_truncated_untruncNorm`: companion `eq:clustertrunc` (`L1987`) bound
  with `‖Ψ_{b,N}‖²` in place of `‖Ψ_{b,N}^{(AB)}‖²` via Corollary 4.3.

## Formalization Notes

`eq:clustertrunc` (`L1987`) writes `‖Ψ_{b,N}‖²` in the unnormalized covariance, whereas `L1995`
(exact vanishing over a long elementary block) and `L1999` (the conditioning identity in the proof)
use `‖Ψ_{b,N}^{(AB)}‖²`. Both versions are proved here; see `README.md#formalization-notes`.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open InnerProductSpace
open scoped ComplexConjugate

section Proposition46

private lemma inner_sum_sum_eq_zero_of_pairwise_zero {q N : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (E : Module.End ℂ (CylFockCore q γ)) {α β : Type*} (S₁ : Finset α) (S₂ : Finset β)
    (f₁ : α → CylSectorSpace q γ N) (f₂ : β → CylSectorSpace q γ N)
    (hzero : ∀ x ∈ S₁, ∀ y ∈ S₂,
      ⟪(coreOfSector q γ N (f₁ x) : CylFockSpace q γ),
        (E (coreOfSector q γ N (f₂ y)) : CylFockSpace q γ)⟫_ℂ = 0) :
    ⟪(coreOfSector q γ N (∑ x ∈ S₁, f₁ x) : CylFockSpace q γ),
      (E (coreOfSector q γ N (∑ y ∈ S₂, f₂ y)) : CylFockSpace q γ)⟫_ℂ = 0 := by
  let emb : CylFockCore q γ →ₗ[ℂ] CylFockSpace q γ := Submodule.subtype _
  have hemb : ∀ z : CylFockCore q γ, (z : CylFockSpace q γ) = emb z := fun _ ↦ rfl
  rw [hemb, hemb, map_sum, map_sum, map_sum, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [map_sum, inner_sum]
  exact Finset.sum_eq_zero fun y hy ↦ hzero x hx y hy

private lemma priv_hl_bounds {q d l : ℕ} (hd_large : 3 * q + 9 ≤ d) (hl : l = d / 3) :
    q + 3 ≤ l ∧ 1 ≤ l ∧ 3 ≤ d := by
  omega

private lemma priv_supp_gap {a b_min d l : ℕ} (hsep : a < b_min) (hd : d = b_min - a)
    (hl : l = d / 3) :
    a + 3 * l ≤ b_min := by
  have := Nat.mul_div_le d 3
  omega

private lemma priv_hkA1_le {a q l eb0 eb1 : ℕ} (hl_ge : q + 3 ≤ l) (hlo : eb0 ≤ a)
    (hnot : ¬ (l ≤ eb1 - eb0 ∧ a + q < eb1)) :
    eb1 ≤ a + l - 1 := by
  by_cases hlt : eb1 - eb0 < l
  · omega
  · have hle : eb1 ≤ a + q := by
      by_contra hgt; exact hnot ⟨not_lt.mp hlt, not_le.mp hgt⟩
    omega

private lemma priv_contra_eq {a b_min l eb : ℕ} (hgap : a + 3 * l ≤ b_min) (hl1 : 1 ≤ l)
    (hhi : b_min < eb) (hle : eb ≤ a + l - 1) : False := by
  omega

private lemma priv_mem_RA_bound {a l eb_m11 eb_m12 eb_kA1 : ℕ} (hl1 : 1 ≤ l)
    (hact : eb_m12 - eb_m11 < l) (hm1 : eb_m11 ≤ eb_kA1) (hkA1 : eb_kA1 ≤ a + l - 1) :
    eb_m12 ≤ a + 2 * l - 2 := by
  omega

private lemma priv_contra_RA {a b_min l eb_kB1 eb_n : ℕ} (hgap : a + 3 * l ≤ b_min)
    (hl1 : 1 ≤ l) (hkB : b_min < eb_kB1) (hge : eb_kB1 ≤ eb_n) (hPn : eb_n ≤ a + 2 * l - 2) :
    False := by
  omega

private lemma priv_mem_RB_bound {b_min l eb_m11 eb_m12 eb_kB1 : ℕ}
    (hact : eb_m12 - eb_m11 < l) (hm12 : eb_kB1 ≤ eb_m12) (hkB : b_min < eb_kB1) :
    b_min + 2 ≤ eb_m11 + l := by
  omega

private lemma priv_contra_RB {a b_min l eb_m1 eb_kA1 : ℕ} (hgap : a + 3 * l ≤ b_min)
    (hl1 : 1 ≤ l) (hPm : b_min + 2 ≤ eb_m1 + l) (hmono : eb_m1 ≤ eb_kA1)
    (hkA1 : eb_kA1 ≤ a + l - 1) : False := by
  omega

private lemma priv_contra_nm {a b_min l eb_n eb_m1 : ℕ} (hgap : a + 3 * l ≤ b_min)
    (hl1 : 1 ≤ l) (hPn : eb_n ≤ a + 2 * l - 2) (hPm : b_min + 2 ≤ eb_m1 + l)
    (hmono : eb_m1 ≤ eb_n) : False := by
  omega

private lemma priv_gap_nat {a b_min d q l eb_n eb_m1 : ℕ} (hsep : a < b_min)
    (hd : d = b_min - a) (hdes : eb_n < a + q + l) (hPm : b_min + 2 ≤ eb_m1 + l)
    (hmono : eb_n ≤ eb_m1) :
    d + 3 ≤ (eb_m1 - eb_n) + q + 2 * l := by
  omega

private lemma priv_exp_gap {c : ℝ} (hc : 0 < c) {d l q eb : ℕ} (hl : l = d / 3)
    (hgap : d + 3 ≤ eb + q + 2 * l) :
    Real.exp (-c * (eb : ℝ)) ≤ Real.exp (c * (q : ℝ)) * Real.exp (-c * (d : ℝ) / 3) := by
  have h1 : (d : ℝ) + 3 ≤ (eb : ℝ) + (q : ℝ) + 2 * (l : ℝ) := by exact_mod_cast hgap
  have h2 : 3 * (l : ℝ) ≤ (d : ℝ) := by subst hl; exact_mod_cast Nat.mul_div_le d 3
  have h3 : (d : ℝ) / 3 - (q : ℝ) ≤ (eb : ℝ) := by linarith
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

private def truncSegAll (q : ℕ) {N : ℕ} (b : OrdPartition N) (A B : LocalObs) :
    Finset (Segmentation N) :=
  Finset.univ.filter (isTruncSeg q b (truncIntervalAB q b A B) (obsDist A B / 3))

private def firstRenFn {N k : ℕ} (hk : k < N) (s : Segmentation N) : ℕ :=
  (s.locateMonomer hk).1.M₁ + (s.locateMonomer hk).1.M₂

private def lastRenFn {N k : ℕ} (hk : k < N) (s : Segmentation N) : ℕ :=
  (s.locateMonomer hk).1.M₁

private def renSetA (q : ℕ) {N : ℕ} (b : OrdPartition N) (A B : LocalObs) : Finset ℕ :=
  (Finset.Ioc (elemBlockIdx q b A.maxSupp) (elemBlockIdx q b B.minSupp)).filter
    (fun n ↦ elemBound q b n ≤ A.maxSupp + 2 * (obsDist A B / 3) - 2)

private def renSetB (q : ℕ) {N : ℕ} (b : OrdPartition N) (A B : LocalObs) : Finset ℕ :=
  (Finset.Ioc (elemBlockIdx q b A.maxSupp) (elemBlockIdx q b B.minSupp)).filter
    (fun m ↦ B.minSupp + 2 ≤ elemBound q b (m + 1) + obsDist A B / 3)

private def sliceVecA (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N k : ℕ} (hk : k < N)
    (b : OrdPartition N) (A B : LocalObs) (n : ℕ) : CylSectorSpace q γ N :=
  ∑ s ∈ (truncSegAll q b A B).filter (fun s ↦ firstRenFn hk s = n), cylSegWavefn q γ b s

private def sliceVecB (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N k : ℕ} (hk : k < N)
    (b : OrdPartition N) (A B : LocalObs) (m : ℕ) : CylSectorSpace q γ N :=
  ∑ s ∈ (truncSegAll q b A B).filter (fun s ↦ lastRenFn hk s = m), cylSegWavefn q γ b s

private def sliceVecAB (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N kA kB : ℕ}
    (hkA : kA < N) (hkB : kB < N) (b : OrdPartition N) (A B : LocalObs)
    (nm : ℕ × ℕ) : CylSectorSpace q γ N :=
  ∑ s ∈ (truncSegAll q b A B).filter
      (fun s ↦ firstRenFn hkA s = nm.1 ∧ lastRenFn hkB s = nm.2),
    cylSegWavefn q γ b s

private def firstSliceVec (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) (A B : LocalObs) (n : ℕ) : CylSectorSpace q γ (n - 0) :=
  if hn : n ≤ N then
    ∑ s₁ ∈ (Finset.univ.filter (isTruncSeg q (voidSegment b 0 n hn)
        (subMonomerSet (truncIntervalAB q b A B) 0 n) (obsDist A B / 3))).filter
      (fun s₁ : Segmentation (n - 0) ↦
        ∀ r ∈ Finset.Ioo (elemBlockIdx q b A.maxSupp) n, ¬ s₁.hasBoundaryAt r),
      cylSegWavefn q γ (voidSegment b 0 n hn) s₁
  else 0

private def lastSliceVec (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) (A B : LocalObs) (m : ℕ) : CylSectorSpace q γ (N - m) :=
  ∑ s₂ ∈ (Finset.univ.filter (isTruncSeg q (voidSegment b m N le_rfl)
      (subMonomerSet (truncIntervalAB q b A B) m N) (obsDist A B / 3))).filter
    (fun s₂ : Segmentation (N - m) ↦
      ∀ r ∈ Finset.Ioc m (elemBlockIdx q b B.minSupp), ¬ s₂.hasBoundaryAt (r - m)),
    cylSegWavefn q γ (voidSegment b m N le_rfl) s₂

private def sliceTermA (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) (A B : LocalObs) (n : ℕ) : ℂ :=
  ⟪(coreOfSector q γ (n - 0) (firstSliceVec q γ b A B n) : CylFockSpace q γ),
    (A.toEnd q γ (coreOfSector q γ (n - 0) (firstSliceVec q γ b A B n)) : CylFockSpace q γ)⟫_ℂ

private def sliceTermB (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) (A B : LocalObs) (m : ℕ) : ℂ :=
  ⟪(coreOfSector q γ (N - m)
      (cylOrbitalShift q γ (elemBound q b m) (N - m) (lastSliceVec q γ b A B m)) :
      CylFockSpace q γ),
    (B.toEnd q γ (coreOfSector q γ (N - m)
      (cylOrbitalShift q γ (elemBound q b m) (N - m) (lastSliceVec q γ b A B m))) :
      CylFockSpace q γ)⟫_ℂ

private def subBlockSq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) (A B : LocalObs) (u v : ℕ) : ℝ :=
  if hv : v ≤ N then ‖cylBlockWavefnAB q γ b A B u v hv‖ ^ 2 else 0

private lemma firstSliceVec_of_le (q : ℕ) {N : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (A B : LocalObs) {n : ℕ} (hn : n ≤ N) :
    firstSliceVec q γ b A B n =
      ∑ s₁ ∈ (Finset.univ.filter (isTruncSeg q (voidSegment b 0 n hn)
          (subMonomerSet (truncIntervalAB q b A B) 0 n) (obsDist A B / 3))).filter
        (fun s₁ : Segmentation (n - 0) ↦
          ∀ r ∈ Finset.Ioo (elemBlockIdx q b A.maxSupp) n, ¬ s₁.hasBoundaryAt r),
        cylSegWavefn q γ (voidSegment b 0 n hn) s₁ := by
  simp only [firstSliceVec, hn, ↓reduceDIte]

private lemma subBlockSq_of_le (q : ℕ) {N : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (A B : LocalObs) {u v : ℕ} (hv : v ≤ N) :
    subBlockSq q γ b A B u v = ‖cylBlockWavefnAB q γ b A B u v hv‖ ^ 2 := by
  simp only [subBlockSq, hv, ↓reduceDIte]

private lemma filter_congr_def {α : Type*} (F G : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hFG : F = G) (hpq : ∀ x, p x ↔ q x) :
    F.filter p = G.filter q := by
  ext x
  exact Finset.mem_filter.trans ((and_congr (by rw [hFG]) (hpq x)).trans Finset.mem_filter.symm)

private lemma renSet_mem_and_le {q N : ℕ} (b : OrdPartition N) {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) (hd_large : 3 * q + 9 ≤ obsDist A B) :
    (∀ {n : ℕ}, n ∈ renSetA q b A B →
      (elemBlockIdx q b A.maxSupp < n ∧ n ≤ elemBlockIdx q b B.minSupp) ∧
        elemBound q b n ≤ A.maxSupp + 2 * (obsDist A B / 3) - 2) ∧
    (∀ {m : ℕ}, m ∈ renSetB q b A B →
      (elemBlockIdx q b A.maxSupp < m ∧ m ≤ elemBlockIdx q b B.minSupp) ∧
        B.minSupp + 2 ≤ elemBound q b (m + 1) + obsDist A B / 3) ∧
    (∀ {n m : ℕ}, n ∈ renSetA q b A B → m ∈ renSetB q b A B → n ≤ m) := by
  have hd_eq := obsDist_eq_sub_of_maxSupp_lt_minSupp hsep
  obtain ⟨_, hl1, _⟩ := priv_hl_bounds hd_large rfl
  have hsupp_gap := priv_supp_gap hsep hd_eq rfl
  have hRA : ∀ {n : ℕ}, n ∈ renSetA q b A B →
      (elemBlockIdx q b A.maxSupp < n ∧ n ≤ elemBlockIdx q b B.minSupp) ∧
        elemBound q b n ≤ A.maxSupp + 2 * (obsDist A B / 3) - 2 := fun h ↦ by
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_Ioc.mp hi, hp⟩
  have hRB : ∀ {m : ℕ}, m ∈ renSetB q b A B →
      (elemBlockIdx q b A.maxSupp < m ∧ m ≤ elemBlockIdx q b B.minSupp) ∧
        B.minSupp + 2 ≤ elemBound q b (m + 1) + obsDist A B / 3 := fun h ↦ by
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_Ioc.mp hi, hp⟩
  refine ⟨hRA, hRB, fun hn hm ↦ ?_⟩
  by_contra hgt
  exact priv_contra_nm hsupp_gap hl1 (hRA hn).2 (hRB hm).2
    (elemBound_mono q b (not_le.mp hgt))

private lemma sliceVec_sums {q N : ℕ} (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N)
    {A B : LocalObs} (hsep : A.maxSupp < B.minSupp) (hd_large : 3 * q + 9 ≤ obsDist A B)
    (hBN : B.minSupp < elemBound q b N)
    (hkA_lt : elemBlockIdx q b A.maxSupp < N) (hkB_lt : elemBlockIdx q b B.minSupp < N)
    (hnot_des : ¬ (obsDist A B / 3 ≤
        elemBound q b (elemBlockIdx q b A.maxSupp + 1) -
          elemBound q b (elemBlockIdx q b A.maxSupp) ∧
      A.maxSupp + q < elemBound q b (elemBlockIdx q b A.maxSupp + 1))) :
    cylWavefnAB q γ b A B = ∑ n ∈ renSetA q b A B, sliceVecA q γ hkA_lt b A B n ∧
    cylWavefnAB q γ b A B = ∑ m ∈ renSetB q b A B, sliceVecB q γ hkB_lt b A B m ∧
    cylWavefnAB q γ b A B =
      ∑ nm ∈ renSetA q b A B ×ˢ renSetB q b A B, sliceVecAB q γ hkA_lt hkB_lt b A B nm := by
  let d := obsDist A B
  let l := d / 3
  let I := truncIntervalAB q b A B
  let kA := elemBlockIdx q b A.maxSupp
  let kB := elemBlockIdx q b B.minSupp
  have hd_eq : d = B.minSupp - A.maxSupp := obsDist_eq_sub_of_maxSupp_lt_minSupp hsep
  obtain ⟨hl_ge, hl1, _⟩ := priv_hl_bounds hd_large rfl
  have hsupp_gap : A.maxSupp + 3 * l ≤ B.minSupp := priv_supp_gap hsep hd_eq rfl
  have hkAB_le : kA ≤ kB := elemBlockIdx_mono q b hsep.le
  have hkA1_le : elemBound q b (kA + 1) ≤ A.maxSupp + l - 1 :=
    priv_hkA1_le hl_ge (elemBound_elemBlockIdx_le b A.maxSupp) hnot_des
  have hkB_hi : B.minSupp < elemBound q b (kB + 1) := lt_elemBound_elemBlockIdx_succ b hBN
  have hkA_lt_kB : kA < kB :=
    lt_of_le_of_ne hkAB_le fun heq ↦ priv_contra_eq hsupp_gap hl1 hkB_hi (heq ▸ hkA1_le)
  have hkA_I : kA ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.sub_le kA d, hkA_lt_kB.le.trans (Nat.le_add_right kB d)⟩, hkA_lt⟩
  have hkB_I : kB ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(Nat.sub_le kA d).trans hkA_lt_kB.le, Nat.le_add_right kB d⟩, hkB_lt⟩
  have hmem_RA : ∀ s ∈ truncSegAll q b A B, firstRenFn hkA_lt s ∈ renSetA q b A B := by
    intro s hs
    have htr := (Finset.mem_filter.mp hs).2
    obtain ⟨sp, hsp_eq, hto⟩ : ∃ sp, sp = (s.locateMonomer hkA_lt).1 ∧ sp.toSeg = s :=
      ⟨(s.locateMonomer hkA_lt).1, rfl, (s.locateMonomer hkA_lt).2⟩
    have hfs : firstRenFn hkA_lt s = sp.M₁ + sp.M₂ := by rw [firstRenFn, ← hsp_eq]
    have hact := htr kA hkA_I
    rw [← hto, monomerActiveLen_toSeg q hkA_lt b sp,
      irredSegLen_voidSegment q b (Nat.lt_add_of_pos_right sp.M₂_pos)
        ((Nat.le_add_right (sp.M₁ + sp.M₂) sp.M₃).trans sp.sum_eq.le)] at hact
    have hM1 : elemBound q b (sp.M₁ + 1) ≤ elemBound q b (kA + 1) :=
      elemBound_mono q b (Nat.succ_le_succ sp.le_idx)
    have hPn : elemBound q b (firstRenFn hkA_lt s) ≤ A.maxSupp + 2 * l - 2 := by
      rw [hfs]; exact priv_mem_RA_bound hl1 hact hM1 hkA1_le
    have hn_le_kB : firstRenFn hkA_lt s ≤ kB := by
      by_contra hgt
      exact priv_contra_RA hsupp_gap hl1 hkB_hi (elemBound_mono q b (not_le.mp hgt)) hPn
    have hkA_lt_fn : kA < firstRenFn hkA_lt s := by rw [hfs]; exact sp.idx_lt
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkA_lt_fn, hn_le_kB⟩, hPn⟩
  have hmem_RB : ∀ s ∈ truncSegAll q b A B, lastRenFn hkB_lt s ∈ renSetB q b A B := by
    intro s hs
    have htr := (Finset.mem_filter.mp hs).2
    obtain ⟨sp, hsp_eq, hto⟩ : ∃ sp, sp = (s.locateMonomer hkB_lt).1 ∧ sp.toSeg = s :=
      ⟨(s.locateMonomer hkB_lt).1, rfl, (s.locateMonomer hkB_lt).2⟩
    have hls : lastRenFn hkB_lt s = sp.M₁ := by rw [lastRenFn, ← hsp_eq]
    have hact := htr kB hkB_I
    rw [← hto, monomerActiveLen_toSeg q hkB_lt b sp,
      irredSegLen_voidSegment q b (Nat.lt_add_of_pos_right sp.M₂_pos)
        ((Nat.le_add_right (sp.M₁ + sp.M₂) sp.M₃).trans sp.sum_eq.le)] at hact
    have hM12 : elemBound q b (kB + 1) ≤ elemBound q b (sp.M₁ + sp.M₂) :=
      elemBound_mono q b sp.idx_lt
    have hPm : B.minSupp + 2 ≤ elemBound q b (lastRenFn hkB_lt s + 1) + l := by
      rw [hls]; exact priv_mem_RB_bound hact hM12 hkB_hi
    have hm_gt_kA : kA < lastRenFn hkB_lt s := by
      by_contra hle
      exact priv_contra_RB hsupp_gap hl1 hPm
        (elemBound_mono q b (Nat.succ_le_succ (not_lt.mp hle))) hkA1_le
    have hfn_le_kB : lastRenFn hkB_lt s ≤ kB := by rw [hls]; exact sp.le_idx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_gt_kA, hfn_le_kB⟩, hPm⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [cylWavefnAB_def, cylWavefnABWith_def, cylTruncWavefn_def, sliceVecA]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; rw [Finset.mem_biUnion]
      exact ⟨fun hs ↦ ⟨firstRenFn hkA_lt s, hmem_RA s hs, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩,
        fun ⟨_, _, hs⟩ ↦ (Finset.mem_filter.mp hs).1⟩
    · intro n₁ _ n₂ _ hne t ht₁ ht₂ s hs
      exact False.elim (hne ((Finset.mem_filter.mp (ht₁ hs)).2.symm.trans
        (Finset.mem_filter.mp (ht₂ hs)).2))
  · simp only [cylWavefnAB_def, cylWavefnABWith_def, cylTruncWavefn_def, sliceVecB]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; rw [Finset.mem_biUnion]
      exact ⟨fun hs ↦ ⟨lastRenFn hkB_lt s, hmem_RB s hs, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩,
        fun ⟨_, _, hs⟩ ↦ (Finset.mem_filter.mp hs).1⟩
    · intro m₁ _ m₂ _ hne t ht₁ ht₂ s hs
      exact False.elim (hne ((Finset.mem_filter.mp (ht₁ hs)).2.symm.trans
        (Finset.mem_filter.mp (ht₂ hs)).2))
  · simp only [cylWavefnAB_def, cylWavefnABWith_def, cylTruncWavefn_def, sliceVecAB]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; rw [Finset.mem_biUnion]
      exact ⟨fun hs ↦ ⟨(firstRenFn hkA_lt s, lastRenFn hkB_lt s),
          Finset.mem_product.mpr ⟨hmem_RA s hs, hmem_RB s hs⟩,
          Finset.mem_filter.mpr ⟨hs, rfl, rfl⟩⟩,
        fun ⟨_, _, hs⟩ ↦ (Finset.mem_filter.mp hs).1⟩
    · intro p₁ _ p₂ _ hne t ht₁ ht₂ s hs
      obtain ⟨_, e1a, e1b⟩ := Finset.mem_filter.mp (ht₁ hs)
      obtain ⟨_, e2a, e2b⟩ := Finset.mem_filter.mp (ht₂ hs)
      exact False.elim (hne (Prod.ext (e1a.symm.trans e2a) (e1b.symm.trans e2b)))

private lemma mem_Ioc_elemBlockIdx_bounds {q N : ℕ} (b : OrdPartition N) {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) (hBN : B.minSupp < elemBound q b N)
    (hkB_lt : elemBlockIdx q b B.minSupp < N) {r : ℕ}
    (hr : r ∈ Finset.Ioc (elemBlockIdx q b A.maxSupp) (elemBlockIdx q b B.minSupp)) :
    1 ≤ r ∧ r < N ∧ A.maxSupp < elemBound q b r ∧ elemBound q b r ≤ B.minSupp := by
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
  exact ⟨Nat.one_le_of_lt hr1, hr2.trans_lt hkB_lt,
    (lt_elemBound_elemBlockIdx_succ b (hsep.trans hBN)).trans_le (elemBound_mono q b hr1),
    (elemBound_mono q b hr2).trans (elemBound_elemBlockIdx_le b B.minSupp)⟩

private lemma sliceVec_offDiag_zero {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {A B : LocalObs} (hsep : A.maxSupp < B.minSupp)
    (hd_large : 3 * q + 9 ≤ obsDist A B) (hBN : B.minSupp < elemBound q b N)
    (hkA_lt : elemBlockIdx q b A.maxSupp < N) (hkB_lt : elemBlockIdx q b B.minSupp < N) :
    (∀ n₁ ∈ renSetA q b A B, ∀ n₂ ∈ renSetA q b A B, n₁ ≠ n₂ →
      ⟪(coreOfSector q γ N (sliceVecA q γ hkA_lt b A B n₁) : CylFockSpace q γ),
        (A.toEnd q γ (coreOfSector q γ N (sliceVecA q γ hkA_lt b A B n₂)) :
          CylFockSpace q γ)⟫_ℂ = 0) ∧
    (∀ m₁ ∈ renSetB q b A B, ∀ m₂ ∈ renSetB q b A B, m₁ ≠ m₂ →
      ⟪(coreOfSector q γ N (sliceVecB q γ hkB_lt b A B m₁) : CylFockSpace q γ),
        (B.toEnd q γ (coreOfSector q γ N (sliceVecB q γ hkB_lt b A B m₂)) :
          CylFockSpace q γ)⟫_ℂ = 0) ∧
    (∀ p₁ ∈ renSetA q b A B ×ˢ renSetB q b A B,
      ∀ p₂ ∈ renSetA q b A B ×ˢ renSetB q b A B, p₁ ≠ p₂ →
      ⟪(coreOfSector q γ N (sliceVecAB q γ hkA_lt hkB_lt b A B p₁) : CylFockSpace q γ),
        ((A.toEnd q γ * B.toEnd q γ)
          (coreOfSector q γ N (sliceVecAB q γ hkA_lt hkB_lt b A B p₂)) :
          CylFockSpace q γ)⟫_ℂ = 0) := by
  let kA := elemBlockIdx q b A.maxSupp
  let kB := elemBlockIdx q b B.minSupp
  obtain ⟨hRA_mem, hRB_mem, hn_le_m⟩ := renSet_mem_and_le b hsep hd_large
  have hr_bounds := fun {r : ℕ} (hr : r ∈ Finset.Ioc kA kB) ↦
    mem_Ioc_elemBlockIdx_bounds b hsep hBN hkB_lt hr
  have hdiff_first : ∀ {s₁ s₂ : Segmentation N} {n₁ n₂ : ℕ},
      firstRenFn hkA_lt s₁ = n₁ → firstRenFn hkA_lt s₂ = n₂ → n₁ ≠ n₂ →
      let r := min n₁ n₂
      kA < r ∧ r ≤ max n₁ n₂ ∧ ¬ (s₁.hasBoundaryAt r ↔ s₂.hasBoundaryAt r) := by
    intro s₁ s₂ n₁ n₂ hf1 hf2 hne r
    rw [firstRenFn] at hf1 hf2
    have hg1 : kA < n₁ := hf1 ▸ (firstRen_spec hkA_lt s₁).1
    have hb1 : s₁.hasBoundaryAt n₁ := hf1 ▸ (firstRen_spec hkA_lt s₁).2.2.1
    have hno1 : ∀ x ∈ Finset.Ioo kA n₁, ¬ s₁.hasBoundaryAt x :=
      hf1 ▸ (firstRen_spec hkA_lt s₁).2.2.2
    have hg2 : kA < n₂ := hf2 ▸ (firstRen_spec hkA_lt s₂).1
    have hb2 : s₂.hasBoundaryAt n₂ := hf2 ▸ (firstRen_spec hkA_lt s₂).2.2.1
    have hno2 : ∀ x ∈ Finset.Ioo kA n₂, ¬ s₂.hasBoundaryAt x :=
      hf2 ▸ (firstRen_spec hkA_lt s₂).2.2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hr_eq : r = n₁ := min_eq_left hlt.le
      refine ⟨hr_eq.symm ▸ hg1, min_le_max, ?_⟩
      rw [hr_eq]; intro hiff
      exact hno2 n₁ (Finset.mem_Ioo.mpr ⟨hg1, hlt⟩) (hiff.mp hb1)
    · have hr_eq : r = n₂ := min_eq_right hgt.le
      refine ⟨hr_eq.symm ▸ hg2, min_le_max, ?_⟩
      rw [hr_eq]; intro hiff
      exact hno1 n₂ (Finset.mem_Ioo.mpr ⟨hg2, hgt⟩) (hiff.mpr hb2)
  have hdiff_last : ∀ {s₁ s₂ : Segmentation N} {m₁ m₂ : ℕ},
      lastRenFn hkB_lt s₁ = m₁ → lastRenFn hkB_lt s₂ = m₂ → m₁ ≠ m₂ →
      let r := max m₁ m₂
      min m₁ m₂ ≤ r ∧ r ≤ kB ∧ ¬ (s₁.hasBoundaryAt r ↔ s₂.hasBoundaryAt r) := by
    intro s₁ s₂ m₁ m₂ hl1' hl2' hne r
    rw [lastRenFn] at hl1' hl2'
    have hle1 : m₁ ≤ kB := hl1' ▸ (lastRen_spec hkB_lt s₁).1
    have hb1 : s₁.hasBoundaryAt m₁ := hl1' ▸ (lastRen_spec hkB_lt s₁).2.1
    have hno1 : ∀ x ∈ Finset.Ioc m₁ kB, ¬ s₁.hasBoundaryAt x :=
      hl1' ▸ (lastRen_spec hkB_lt s₁).2.2
    have hle2 : m₂ ≤ kB := hl2' ▸ (lastRen_spec hkB_lt s₂).1
    have hb2 : s₂.hasBoundaryAt m₂ := hl2' ▸ (lastRen_spec hkB_lt s₂).2.1
    have hno2 : ∀ x ∈ Finset.Ioc m₂ kB, ¬ s₂.hasBoundaryAt x :=
      hl2' ▸ (lastRen_spec hkB_lt s₂).2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hr_eq : r = m₂ := max_eq_right hlt.le
      refine ⟨min_le_max, hr_eq.symm ▸ hle2, ?_⟩
      rw [hr_eq]; intro hiff
      exact hno1 m₂ (Finset.mem_Ioc.mpr ⟨hlt, hle2⟩) (hiff.mpr hb2)
    · have hr_eq : r = m₁ := max_eq_left hgt.le
      refine ⟨min_le_max, hr_eq.symm ▸ hle1, ?_⟩
      rw [hr_eq]; intro hiff
      exact hno2 m₁ (Finset.mem_Ioc.mpr ⟨hgt, hle1⟩) (hiff.mp hb1)
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ hn₁ n₂ hn₂ hne
    obtain ⟨⟨_, hn₁_le⟩, _⟩ := hRA_mem hn₁
    obtain ⟨⟨_, hn₂_le⟩, _⟩ := hRA_mem hn₂
    unfold sliceVecA
    exact inner_sum_sum_eq_zero_of_pairwise_zero γ (A.toEnd q γ)
      ((truncSegAll q b A B).filter fun s ↦ firstRenFn hkA_lt s = n₁)
      ((truncSegAll q b A B).filter fun s ↦ firstRenFn hkA_lt s = n₂)
      (cylSegWavefn q γ b) (cylSegWavefn q γ b) fun s₁ hs₁ s₂ hs₂ ↦ by
        obtain ⟨hr_gt, hr_le, hdiff⟩ := hdiff_first
          (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2 hne
        obtain ⟨hr1, hrN, hAr, _⟩ := hr_bounds
          (Finset.mem_Ioc.mpr ⟨hr_gt, hr_le.trans (max_le hn₁_le hn₂_le)⟩)
        exact inner_segWavefn_A_eq_zero_of_boundary_ne hq hr1 hrN γ b hAr hdiff
  · intro m₁ hm₁ m₂ hm₂ hne
    obtain ⟨⟨hm₁_gt, _⟩, _⟩ := hRB_mem hm₁
    obtain ⟨⟨hm₂_gt, _⟩, _⟩ := hRB_mem hm₂
    unfold sliceVecB
    exact inner_sum_sum_eq_zero_of_pairwise_zero γ (B.toEnd q γ)
      ((truncSegAll q b A B).filter fun s ↦ lastRenFn hkB_lt s = m₁)
      ((truncSegAll q b A B).filter fun s ↦ lastRenFn hkB_lt s = m₂)
      (cylSegWavefn q γ b) (cylSegWavefn q γ b) fun s₁ hs₁ s₂ hs₂ ↦ by
        obtain ⟨hr_ge, hr_le, hdiff⟩ := hdiff_last
          (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2 hne
        obtain ⟨hr1, hrN, _, hBr⟩ := hr_bounds
          (Finset.mem_Ioc.mpr ⟨(lt_min hm₁_gt hm₂_gt).trans_le hr_ge, hr_le⟩)
        exact inner_segWavefn_B_eq_zero_of_boundary_ne hq hr1 hrN γ b hBr hdiff
  · intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨hn₁R, hm₁R⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hn₂R, hm₂R⟩ := Finset.mem_product.mp hp₂
    obtain ⟨⟨hn₁_gt, hn₁_le⟩, _⟩ := hRA_mem hn₁R
    obtain ⟨⟨hm₁_gt, hm₁_le⟩, _⟩ := hRB_mem hm₁R
    obtain ⟨⟨hn₂_gt, hn₂_le⟩, _⟩ := hRA_mem hn₂R
    obtain ⟨⟨hm₂_gt, hm₂_le⟩, _⟩ := hRB_mem hm₂R
    have hc₁ : p₂.1 ≤ p₁.2 := hn_le_m hn₂R hm₁R
    have hc₂ : p₁.1 ≤ p₂.2 := hn_le_m hn₁R hm₂R
    unfold sliceVecAB
    refine inner_sum_sum_eq_zero_of_pairwise_zero γ (A.toEnd q γ * B.toEnd q γ)
      ((truncSegAll q b A B).filter fun s ↦
        firstRenFn hkA_lt s = p₁.1 ∧ lastRenFn hkB_lt s = p₁.2)
      ((truncSegAll q b A B).filter fun s ↦
        firstRenFn hkA_lt s = p₂.1 ∧ lastRenFn hkB_lt s = p₂.2)
      (cylSegWavefn q γ b) (cylSegWavefn q γ b) fun s₁ hs₁ s₂ hs₂ ↦ ?_
    obtain ⟨_, hf1, hl1'⟩ := Finset.mem_filter.mp hs₁
    obtain ⟨_, hf2, hl2'⟩ := Finset.mem_filter.mp hs₂
    have hbn₁ : s₁.hasBoundaryAt p₁.1 :=
      (show (s₁.locateMonomer hkA_lt).1.M₁ + (s₁.locateMonomer hkA_lt).1.M₂ = p₁.1 from hf1) ▸
        (firstRen_spec hkA_lt s₁).2.2.1
    have hbm₁ : s₁.hasBoundaryAt p₁.2 :=
      (show (s₁.locateMonomer hkB_lt).1.M₁ = p₁.2 from hl1') ▸ (lastRen_spec hkB_lt s₁).2.1
    have hbn₂ : s₂.hasBoundaryAt p₂.1 :=
      (show (s₂.locateMonomer hkA_lt).1.M₁ + (s₂.locateMonomer hkA_lt).1.M₂ = p₂.1 from hf2) ▸
        (firstRen_spec hkA_lt s₂).2.2.1
    have hbm₂ : s₂.hasBoundaryAt p₂.2 :=
      (show (s₂.locateMonomer hkB_lt).1.M₁ = p₂.2 from hl2') ▸ (lastRen_spec hkB_lt s₂).2.1
    by_cases hne1 : p₁.1 ≠ p₂.1
    · obtain ⟨hr_gt, hr_le, hdiff⟩ := hdiff_first hf1 hf2 hne1
      exact inner_segWavefn_AB_eq_zero_of_boundary_ne hq γ b hsep hBN
        ⟨hn₁_gt, hn₁_le, hbn₁⟩ ⟨hm₁_gt, hm₁_le, hbm₁⟩
        ⟨hn₂_gt, hn₂_le, hbn₂⟩ ⟨hm₂_gt, hm₂_le, hbm₂⟩ hc₁ hc₂
        hr_gt (hr_le.trans (max_le hn₁_le hn₂_le)) hdiff
    · push Not at hne1
      have hne2 : p₁.2 ≠ p₂.2 := fun h2 ↦ hne (Prod.ext hne1 h2)
      obtain ⟨hr_ge, hr_le, hdiff⟩ := hdiff_last hl1' hl2' hne2
      exact inner_segWavefn_AB_eq_zero_of_boundary_ne hq γ b hsep hBN
        ⟨hn₁_gt, hn₁_le, hbn₁⟩ ⟨hm₁_gt, hm₁_le, hbm₁⟩
        ⟨hn₂_gt, hn₂_le, hbn₂⟩ ⟨hm₂_gt, hm₂_le, hbm₂⟩ hc₁ hc₂
        ((lt_min hm₁_gt hm₂_gt).trans_le hr_ge) hr_le hdiff

private lemma sliceVecAB_diag_eq {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {A B : LocalObs} (hsep : A.maxSupp < B.minSupp)
    (hd_large : 3 * q + 9 ≤ obsDist A B) (hBN : B.minSupp < elemBound q b N)
    (hkA_lt : elemBlockIdx q b A.maxSupp < N) (hkB_lt : elemBlockIdx q b B.minSupp < N) :
    ∀ nm ∈ renSetA q b A B ×ˢ renSetB q b A B,
      ⟪(coreOfSector q γ N (sliceVecAB q γ hkA_lt hkB_lt b A B nm) : CylFockSpace q γ),
        ((A.toEnd q γ * B.toEnd q γ)
          (coreOfSector q γ N (sliceVecAB q γ hkA_lt hkB_lt b A B nm)) :
          CylFockSpace q γ)⟫_ℂ =
        sliceTermA q γ b A B nm.1 * sliceTermB q γ b A B nm.2 *
          ((subBlockSq q γ b A B nm.1 nm.2 : ℝ) : ℂ) := by
  let l := obsDist A B / 3
  let I := truncIntervalAB q b A B
  let kA := elemBlockIdx q b A.maxSupp
  let kB := elemBlockIdx q b B.minSupp
  obtain ⟨_, hl1, _⟩ := priv_hl_bounds hd_large rfl
  obtain ⟨hRA_mem, hRB_mem, hn_le_m⟩ := renSet_mem_and_le b hsep hd_large
  have hr_bounds := fun {r : ℕ} (hr : r ∈ Finset.Ioc kA kB) ↦
    mem_Ioc_elemBlockIdx_bounds b hsep hBN hkB_lt hr
  have hcore_cast : ∀ {M K : ℕ} (h : M = K) (w : CylSectorSpace q γ M),
      coreOfSector q γ K (cylSectorCast q γ h w) = coreOfSector q γ M w := by
    rintro M K rfl w; rw [cylSectorCast_refl]
  intro ⟨n, m⟩ hnm_mem
  obtain ⟨hnR, hmR⟩ := Finset.mem_product.mp hnm_mem
  obtain ⟨⟨hn_gt, hn_le⟩, _⟩ := hRA_mem hnR
  obtain ⟨⟨hm_gt, hm_le⟩, _⟩ := hRB_mem hmR
  obtain ⟨hn1, _, hAn, _⟩ := hr_bounds (Finset.mem_Ioc.mpr ⟨hn_gt, hn_le⟩)
  obtain ⟨hm1, _, hAm, hBm⟩ := hr_bounds (Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩)
  have hnm : n ≤ m := hn_le_m hnR hmR
  have hmN : m ≤ N := hm_le.trans hkB_lt.le
  have hnN : n ≤ N := hnm.trans hmN
  have hu_eq := firstSliceVec_of_le q γ b A B hnN
  have hnm_cast : (n - 0) + (m - n) = m - 0 := by simp [Nat.add_sub_of_le hnm]
  obtain ⟨w0m, hw0m_def⟩ :
      ∃ x, x = cylSectorCast q γ hnm_cast
        (cylOdot q γ (voidSegment b 0 n hnN) (firstSliceVec q γ b A B n)
          (cylBlockWavefnAB q γ b A B n m hmN)) := ⟨_, rfl⟩
  have hfilt_eq : (truncSegAll q b A B).filter
        (fun s ↦ firstRenFn hkA_lt s = (n, m).1 ∧ lastRenFn hkB_lt s = (n, m).2) =
      (Finset.univ.filter (isTruncSeg q b I l)).filter
        (fun s : Segmentation N ↦
          (s.locateMonomer hkA_lt).1.M₁ + (s.locateMonomer hkA_lt).1.M₂ = n ∧
            (s.locateMonomer hkB_lt).1.M₁ = m) :=
    filter_congr_def _ _ _ _ rfl fun _ ↦ Iff.rfl
  have hsum_odot : sliceVecAB q γ hkA_lt hkB_lt b A B (n, m) =
      cylSectorCast q γ (by omega : (m - 0) + (N - m) = N)
        (cylOdot q γ (voidSegment b 0 m hmN)
          (cylSectorCast q γ hnm_cast
            (cylOdot q γ (voidSegment b 0 n hnN)
              (∑ s₁ ∈ (Finset.univ.filter (isTruncSeg q (voidSegment b 0 n hnN)
                  (subMonomerSet I 0 n) l)).filter
                (fun s₁ : Segmentation (n - 0) ↦ ∀ r ∈ Finset.Ioo kA n, ¬ s₁.hasBoundaryAt r),
                cylSegWavefn q γ (voidSegment b 0 n hnN) s₁)
              (cylBlockWavefnAB q γ b A B n m hmN)))
          (lastSliceVec q γ b A B m)) :=
    (congrArg (fun S ↦ ∑ seg ∈ S, cylSegWavefn q γ b seg) hfilt_eq).trans
      (bothRen_slice_eq_odot hq hkA_lt hkB_lt hn_gt hnm hm_le (A := A) (B := B) hl1 γ b)
  have hv_eq : coreOfSector q γ N (sliceVecAB q γ hkA_lt hkB_lt b A B (n, m)) =
      coreOfSector q γ ((m - 0) + (N - m))
        (cylOdot q γ (voidSegment b 0 m hmN) w0m (lastSliceVec q γ b A B m)) := by
    refine (congrArg (coreOfSector q γ N) hsum_odot).trans ?_
    rw [hcore_cast, ← hu_eq, ← hw0m_def]
  have hSm := shift_voidSegment_zero_eq_elemBound q hm1 hmN b
  have hSn := shift_voidSegment_zero_eq_elemBound q hn1 hnN b
  have hAm_S : A.maxSupp < q * (m - 0) + (voidSegment b 0 m hmN).lastVal := hSm.symm ▸ hAm
  have hBm_S : q * (m - 0) + (voidSegment b 0 m hmN).lastVal ≤ B.minSupp := hSm.symm ▸ hBm
  have hAn_S : A.maxSupp < q * (n - 0) + (voidSegment b 0 n hnN).lastVal := hSn.symm ▸ hAn
  have hw0m_lt : ∀ mu : SectorPart q (m - 0),
      ⟪cylSectorOrbital q γ (m - 0) mu, w0m⟫_ℂ ≠ 0 →
        ∀ i : Fin (m - 0), mu.1 i < q * (m - 0) + (voidSegment b 0 m hmN).lastVal := by
    intro mu hmu
    have hw_sum : w0m = ∑ p12 ∈ ((Finset.univ.filter
          (isTruncSeg q (voidSegment b 0 n hnN) (subMonomerSet I 0 n) l)).filter
          (fun s₁ : Segmentation (n - 0) ↦ ∀ r ∈ Finset.Ioo kA n, ¬ s₁.hasBoundaryAt r)) ×ˢ
        Finset.univ.filter (isTruncSeg q (voidSegment b n m hmN) (subMonomerSet I n m) l),
        cylSegWavefn q γ (voidSegment b 0 m hmN)
          ((p12.1.append p12.2).cast hnm_cast) := by
      rw [hw0m_def, hu_eq, cylBlockWavefnAB_def, cylTruncWavefn_def, clm_sum_apply₂, map_sum]
      simp_rw [map_sum]; rw [← Finset.sum_product']
      exact Finset.sum_congr rfl fun p12 _ ↦
        (cylSegWavefn_voidSegment_append hq (Nat.zero_le n) hnm hmN γ b p12.1 p12.2).symm
    exact sum_segWavefn_orbital_lt hq γ _ _ _ mu (hw_sum ▸ hmu)
  have hu_lt : ∀ mu : SectorPart q (n - 0),
      ⟪cylSectorOrbital q γ (n - 0) mu, firstSliceVec q γ b A B n⟫_ℂ ≠ 0 →
        ∀ i : Fin (n - 0), mu.1 i < q * (n - 0) + (voidSegment b 0 n hnN).lastVal :=
    fun mu hmu ↦ sum_segWavefn_orbital_lt hq γ _ _ id mu (hu_eq ▸ hmu)
  have hfac1 := (congrArg₂ (inner ℂ) (congrArg Subtype.val hv_eq)
    (congrArg (fun x : CylFockCore q γ ↦ ((A.toEnd q γ * B.toEnd q γ) x : CylFockSpace q γ))
      hv_eq)).trans
    (inner_cylOdot_mul_sep q γ (voidSegment b 0 m hmN) hAm_S hBm_S w0m w0m
      (lastSliceVec q γ b A B m) (lastSliceVec q γ b A B m) hw0m_lt hw0m_lt)
  have hw_core : coreOfSector q γ (m - 0) w0m =
      coreOfSector q γ ((n - 0) + (m - n))
        (cylOdot q γ (voidSegment b 0 n hnN) (firstSliceVec q γ b A B n)
          (cylBlockWavefnAB q γ b A B n m hmN)) := by
    rw [hw0m_def, hcore_cast]
  have hfac2 := ((congrArg₂ (inner ℂ) (congrArg Subtype.val hw_core)
    (congrArg (fun x : CylFockCore q γ ↦ (A.toEnd q γ x : CylFockSpace q γ)) hw_core)).trans
    (inner_cylOdot_obs_left q γ (voidSegment b 0 n hnN) hAn_S _ _ hu_lt)).trans
    (by rw [← sliceTermA])
  have hfB_eq :
      ⟪(coreOfSector q γ (N - m)
          (cylOrbitalShift q γ (q * (m - 0) + (voidSegment b 0 m hmN).lastVal)
            (N - m) (lastSliceVec q γ b A B m)) : CylFockSpace q γ),
        (B.toEnd q γ (coreOfSector q γ (N - m)
          (cylOrbitalShift q γ (q * (m - 0) + (voidSegment b 0 m hmN).lastVal)
            (N - m) (lastSliceVec q γ b A B m))) : CylFockSpace q γ)⟫_ℂ =
        sliceTermB q γ b A B m := by
    unfold sliceTermB; rw [hSm]
  rw [subBlockSq_of_le q γ b A B hmN]
  exact hfac1.trans ((congrArg₂ (· * ·) hfac2 hfB_eq).trans (by ring))

private lemma sliceVec_diag_eq {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {A B : LocalObs} (hsep : A.maxSupp < B.minSupp)
    (hd_large : 3 * q + 9 ≤ obsDist A B) (hBN : B.minSupp < elemBound q b N)
    (hkA_lt : elemBlockIdx q b A.maxSupp < N) (hkB_lt : elemBlockIdx q b B.minSupp < N) :
    (∀ n ∈ renSetA q b A B,
      ⟪(coreOfSector q γ N (sliceVecA q γ hkA_lt b A B n) : CylFockSpace q γ),
        (A.toEnd q γ (coreOfSector q γ N (sliceVecA q γ hkA_lt b A B n)) :
          CylFockSpace q γ)⟫_ℂ =
        sliceTermA q γ b A B n * ((subBlockSq q γ b A B n N : ℝ) : ℂ)) ∧
    (∀ m ∈ renSetB q b A B,
      ⟪(coreOfSector q γ N (sliceVecB q γ hkB_lt b A B m) : CylFockSpace q γ),
        (B.toEnd q γ (coreOfSector q γ N (sliceVecB q γ hkB_lt b A B m)) :
          CylFockSpace q γ)⟫_ℂ =
        ((subBlockSq q γ b A B 0 m : ℝ) : ℂ) * sliceTermB q γ b A B m) ∧
    (∀ nm ∈ renSetA q b A B ×ˢ renSetB q b A B,
      ⟪(coreOfSector q γ N (sliceVecAB q γ hkA_lt hkB_lt b A B nm) : CylFockSpace q γ),
        ((A.toEnd q γ * B.toEnd q γ)
          (coreOfSector q γ N (sliceVecAB q γ hkA_lt hkB_lt b A B nm)) :
          CylFockSpace q γ)⟫_ℂ =
        sliceTermA q γ b A B nm.1 * sliceTermB q γ b A B nm.2 *
          ((subBlockSq q γ b A B nm.1 nm.2 : ℝ) : ℂ)) := by
  let l := obsDist A B / 3
  let I := truncIntervalAB q b A B
  let kA := elemBlockIdx q b A.maxSupp
  let kB := elemBlockIdx q b B.minSupp
  obtain ⟨_, hl1, _⟩ := priv_hl_bounds hd_large rfl
  obtain ⟨hRA_mem, hRB_mem, _⟩ := renSet_mem_and_le b hsep hd_large
  have hr_bounds := fun {r : ℕ} (hr : r ∈ Finset.Ioc kA kB) ↦
    mem_Ioc_elemBlockIdx_bounds b hsep hBN hkB_lt hr
  have hcore_cast : ∀ {M K : ℕ} (h : M = K) (w : CylSectorSpace q γ M),
      coreOfSector q γ K (cylSectorCast q γ h w) = coreOfSector q γ M w := by
    rintro M K rfl w; rw [cylSectorCast_refl]
  refine ⟨?_, ?_, sliceVecAB_diag_eq hq γ b hsep hd_large hBN hkA_lt hkB_lt⟩
  · intro n hn
    obtain ⟨⟨hn_gt, hn_le⟩, _⟩ := hRA_mem hn
    obtain ⟨hn1, hnN_lt, hAn, _⟩ := hr_bounds (Finset.mem_Ioc.mpr ⟨hn_gt, hn_le⟩)
    have hu_eq := firstSliceVec_of_le q γ b A B hnN_lt.le
    have hfilt_eq : (truncSegAll q b A B).filter (fun s ↦ firstRenFn hkA_lt s = n) =
        (Finset.univ.filter (isTruncSeg q b I l)).filter
          (fun s : Segmentation N ↦
            (s.locateMonomer hkA_lt).1.M₁ + (s.locateMonomer hkA_lt).1.M₂ = n) :=
      filter_congr_def _ _ _ _ rfl fun _ ↦ Iff.rfl
    have hv_eq : coreOfSector q γ N (sliceVecA q γ hkA_lt b A B n) =
        coreOfSector q γ ((n - 0) + (N - n))
          (cylOdot q γ (voidSegment b 0 n hnN_lt.le) (firstSliceVec q γ b A B n)
            (cylBlockWavefnAB q γ b A B n N le_rfl)) := by
      rw [sliceVecA, hfilt_eq, firstRen_slice_eq_odot hq hkA_lt hn_gt hnN_lt.le hl1 γ b,
        hcore_cast, ← hu_eq]
    have hS := shift_voidSegment_zero_eq_elemBound q hn1 hnN_lt.le b
    have hA_S : A.maxSupp < q * (n - 0) + (voidSegment b 0 n hnN_lt.le).lastVal := hS.symm ▸ hAn
    have hu_lt : ∀ mu : SectorPart q (n - 0),
        ⟪cylSectorOrbital q γ (n - 0) mu, firstSliceVec q γ b A B n⟫_ℂ ≠ 0 →
          ∀ i : Fin (n - 0), mu.1 i <
            q * (n - 0) + (voidSegment b 0 n hnN_lt.le).lastVal :=
      fun mu hmu ↦ sum_segWavefn_orbital_lt hq γ _ _ id mu (hu_eq ▸ hmu)
    rw [subBlockSq_of_le q γ b A B le_rfl, sliceTermA]
    exact (congrArg₂ (inner ℂ) (congrArg Subtype.val hv_eq)
      (congrArg (fun x : CylFockCore q γ ↦ (A.toEnd q γ x : CylFockSpace q γ)) hv_eq)).trans
      (inner_cylOdot_obs_left q γ (voidSegment b 0 n hnN_lt.le) hA_S _ _ hu_lt)
  · intro m hm
    obtain ⟨⟨hm_gt, hm_le⟩, _⟩ := hRB_mem hm
    obtain ⟨hm1, _, _, hBm⟩ := hr_bounds (Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩)
    have hmN : m ≤ N := hm_le.trans hkB_lt.le
    have hfilt_eq : (truncSegAll q b A B).filter (fun s ↦ lastRenFn hkB_lt s = m) =
        (Finset.univ.filter (isTruncSeg q b I l)).filter
          (fun s : Segmentation N ↦ (s.locateMonomer hkB_lt).1.M₁ = m) :=
      filter_congr_def _ _ _ _ rfl fun _ ↦ Iff.rfl
    have hv_eq : coreOfSector q γ N (sliceVecB q γ hkB_lt b A B m) =
        coreOfSector q γ ((m - 0) + (N - m))
          (cylOdot q γ (voidSegment b 0 m hmN)
            (cylBlockWavefnAB q γ b A B 0 m hmN) (lastSliceVec q γ b A B m)) := by
      rw [sliceVecB, hfilt_eq, lastRen_slice_eq_odot hq hkB_lt hm_le hl1 γ b, hcore_cast]
      rfl
    have hS := shift_voidSegment_zero_eq_elemBound q hm1 hmN b
    have hB_S : q * (m - 0) + (voidSegment b 0 m hmN).lastVal ≤ B.minSupp := hS.symm ▸ hBm
    have hu_lt : ∀ mu : SectorPart q (m - 0),
        ⟪cylSectorOrbital q γ (m - 0) mu, cylBlockWavefnAB q γ b A B 0 m hmN⟫_ℂ ≠ 0 →
          ∀ i : Fin (m - 0), mu.1 i < q * (m - 0) + (voidSegment b 0 m hmN).lastVal :=
      fun mu hmu ↦ sum_segWavefn_orbital_lt hq γ _ _ id mu
        (by simpa [cylBlockWavefnAB_def, cylTruncWavefn_def] using hmu)
    rw [subBlockSq_of_le q γ b A B hmN]
    have hfac := (congrArg₂ (inner ℂ) (congrArg Subtype.val hv_eq)
      (congrArg (fun x : CylFockCore q γ ↦ (B.toEnd q γ x : CylFockSpace q γ)) hv_eq)).trans
      (inner_cylOdot_obs_right q γ (voidSegment b 0 m hmN) hB_S _ _ hu_lt)
    exact hfac.trans (by unfold sliceTermB; rw [hS])

private lemma truncated_cov_conditioning_eq {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) {A B : LocalObs} (hsep : A.maxSupp < B.minSupp)
    (hd_large : 3 * q + 9 ≤ obsDist A B) (hBN : B.minSupp < elemBound q b N)
    (hkA_lt : elemBlockIdx q b A.maxSupp < N) (hkB_lt : elemBlockIdx q b B.minSupp < N)
    (hnot_des : ¬ (obsDist A B / 3 ≤
        elemBound q b (elemBlockIdx q b A.maxSupp + 1) -
          elemBound q b (elemBlockIdx q b A.maxSupp) ∧
      A.maxSupp + q < elemBound q b (elemBlockIdx q b A.maxSupp + 1))) :
    ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
        ((A.toEnd q γ * B.toEnd q γ)
          (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
      ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) -
    ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
        (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
      ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
        (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ =
    ∑ nm ∈ renSetA q b A B ×ˢ renSetB q b A B,
      sliceTermA q γ b A B nm.1 * sliceTermB q γ b A B nm.2 *
        (((subBlockSq q γ b A B nm.1 nm.2 * ‖cylWavefnAB q γ b A B‖ ^ 2 -
          subBlockSq q γ b A B nm.1 N * subBlockSq q γ b A B 0 nm.2 : ℝ) : ℂ)) := by
  obtain ⟨hsum_vA, hsum_vB, hsum_vAB⟩ :=
    sliceVec_sums γ b hsep hd_large hBN hkA_lt hkB_lt hnot_des
  obtain ⟨hoff_A, hoff_B, hoff_AB⟩ :=
    sliceVec_offDiag_zero hq γ b hsep hd_large hBN hkA_lt hkB_lt
  obtain ⟨hdiag_A, hdiag_B, hdiag_AB⟩ :=
    sliceVec_diag_eq hq γ b hsep hd_large hBN hkA_lt hkB_lt
  have hexp_A : ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
      (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ =
      ∑ n ∈ renSetA q b A B, sliceTermA q γ b A B n * ((subBlockSq q γ b A B n N : ℝ) : ℂ) := by
    have hc := congrArg (coreOfSector q γ N) hsum_vA
    exact (congrArg₂ (inner ℂ) (congrArg Subtype.val hc)
      (congrArg (fun x : CylFockCore q γ ↦ (A.toEnd q γ x : CylFockSpace q γ)) hc)).trans
      ((inner_sum_eq_diag_of_offDiag_zero γ (A.toEnd q γ) (renSetA q b A B)
        (sliceVecA q γ hkA_lt b A B) hoff_A).trans (Finset.sum_congr rfl hdiag_A))
  have hexp_B : ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
      (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ =
      ∑ m ∈ renSetB q b A B, ((subBlockSq q γ b A B 0 m : ℝ) : ℂ) * sliceTermB q γ b A B m := by
    have hc := congrArg (coreOfSector q γ N) hsum_vB
    exact (congrArg₂ (inner ℂ) (congrArg Subtype.val hc)
      (congrArg (fun x : CylFockCore q γ ↦ (B.toEnd q γ x : CylFockSpace q γ)) hc)).trans
      ((inner_sum_eq_diag_of_offDiag_zero γ (B.toEnd q γ) (renSetB q b A B)
        (sliceVecB q γ hkB_lt b A B) hoff_B).trans (Finset.sum_congr rfl hdiag_B))
  have hexp_AB : ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
      ((A.toEnd q γ * B.toEnd q γ)
        (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ =
      ∑ nm ∈ renSetA q b A B ×ˢ renSetB q b A B,
        sliceTermA q γ b A B nm.1 * sliceTermB q γ b A B nm.2 *
          ((subBlockSq q γ b A B nm.1 nm.2 : ℝ) : ℂ) := by
    have hc := congrArg (coreOfSector q γ N) hsum_vAB
    exact (congrArg₂ (inner ℂ) (congrArg Subtype.val hc)
      (congrArg (fun x : CylFockCore q γ ↦ ((A.toEnd q γ * B.toEnd q γ) x : CylFockSpace q γ))
        hc)).trans
      ((inner_sum_eq_diag_of_offDiag_zero γ (A.toEnd q γ * B.toEnd q γ)
        (renSetA q b A B ×ˢ renSetB q b A B) (sliceVecAB q γ hkA_lt hkB_lt b A B) hoff_AB).trans
        (Finset.sum_congr rfl hdiag_AB))
  refine (congrArg₂ (· - ·)
    (congrArg (· * ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ)) hexp_AB)
    (congrArg₂ (· * ·) hexp_A hexp_B)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun nm _ ↦ by push_cast; ring

/-- Parameterized core proof of Proposition 4.6 (`L1983`--`2020`) given bounds `C_A, C_B ≥ 0` on
sub-sum word actions of `A` and `B`. -/
private lemma abs_truncated_cov_of_word_bounds {q N : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) (hd_large : 3 * q + 9 ≤ obsDist A B)
    {CA CB : ℝ} (hCA0 : 0 ≤ CA) (hCB0 : 0 ≤ CB)
    (hA_bound : ∀ {M : ℕ} (b₀ : OrdPartition M) (F : Finset (Segmentation M)),
      ‖((cylCreateList q γ A.createList * cylAnnihilList q γ A.annihilList)
        (coreOfSector q γ M (∑ s ∈ F, cylSegWavefn q γ b₀ s)) : CylFockSpace q γ)‖ ≤
        CA * ‖cylWavefn q γ b₀‖)
    (hB_bound : ∀ (S : ℕ) {M : ℕ} (b₀ : OrdPartition M) (F : Finset (Segmentation M)),
      ‖((cylCreateList q γ B.createList * cylAnnihilList q γ B.annihilList)
        (coreOfSector q γ M (cylOrbitalShift q γ S M (∑ s ∈ F, cylSegWavefn q γ b₀ s))) :
          CylFockSpace q γ)‖ ≤
        CB * ‖cylWavefn q γ b₀‖) :
    ‖⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          ((A.toEnd q γ * B.toEnd q γ)
            (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
        ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) -
      ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
        ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ‖ ≤
      2 * CA * CB * (obsDist A B : ℝ) ^ 4 *
        Real.exp (cylDecayRate q γ * (q : ℝ)) *
        Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
        ‖cylWavefn q γ b‖ ^ 4 := by
  have hrhs_nn : 0 ≤ 2 * CA * CB * (obsDist A B : ℝ) ^ 4 *
      Real.exp (cylDecayRate q γ * (q : ℝ)) *
      Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
      ‖cylWavefn q γ b‖ ^ 4 := by positivity
  set d := obsDist A B
  set l := d / 3
  set I := truncIntervalAB q b A B
  have hd_eq : d = B.minSupp - A.maxSupp := obsDist_eq_sub_of_maxSupp_lt_minSupp hsep
  obtain ⟨_, hl1, hd3⟩ := priv_hl_bounds hd_large rfl
  by_cases hBN : elemBound q b N ≤ B.minSupp
  · have horb : ∀ m : SectorPart q N,
        ⟪cylSectorOrbital q γ N m, cylWavefnAB q γ b A B⟫_ℂ ≠ 0 →
          ∀ i : Fin N, m.1 i < elemBound q b N := fun m hm i ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | _
      · exact i.elim0
      · rw [elemBound_self]
        exact sum_segWavefn_orbital_lt hq γ b _ id m
          (by simpa [cylWavefnAB_def, cylWavefnABWith_def, cylTruncWavefn_def] using hm) i
    obtain ⟨hB0, hAB0⟩ := inner_B_and_AB_eq_zero_of_elemBound_le hq γ b hsep hBN
      (cylWavefnAB q γ b A B) (cylWavefnAB q γ b A B) horb horb
    rw [hAB0, hB0, zero_mul, mul_zero, sub_self, norm_zero]
    exact hrhs_nn
  · push Not at hBN
    have hN1 : 1 ≤ N := by rcases Nat.eq_zero_or_pos N with rfl | h; · simp at hBN
                           exact h
    set kA := elemBlockIdx q b A.maxSupp
    set kB := elemBlockIdx q b B.minSupp
    have hkA_lt : kA < N := elemBlockIdx_lt hN1 b A.maxSupp
    have hkB_lt : kB < N := elemBlockIdx_lt hN1 b B.minSupp
    have hkAB_le : kA ≤ kB := elemBlockIdx_mono q b hsep.le
    by_cases hdes_kA : l ≤ elemBound q b (kA + 1) - elemBound q b kA ∧
        A.maxSupp + q < elemBound q b (kA + 1)
    · have hall_b : ∀ seg ∈ Finset.univ.filter (isTruncSeg q b I l),
          kA = 0 ∨ seg.hasBoundaryAt kA := by
        intro seg hseg
        rcases Nat.eq_zero_or_pos kA with h0 | hkA_pos
        · exact Or.inl h0
        · have hkA_I : kA ∈ I := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.sub_le kA d, hkAB_le.trans (Nat.le_add_right kB d)⟩, hkA_lt⟩
          exact Or.inr (hasBoundaryAt_of_isTruncSeg_long_elem hkA_pos hkA_lt b hkA_I
            hdes_kA.1 (Finset.mem_filter.mp hseg).2)
      let T_tr := Finset.univ.filter (isTruncSeg q b I l)
      have hsum_tr : coreOfSector q γ N (cylWavefnAB q γ b A B) =
          coreOfSector q γ N (∑ s ∈ T_tr, cylSegWavefn q γ b s) :=
        congrArg (coreOfSector q γ N) (cylTruncWavefn_def q γ b I l)
      have hA0 : ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) :
            CylFockSpace q γ)⟫_ℂ = 0 :=
        (congrArg₂ (inner ℂ) (congrArg Subtype.val hsum_tr)
          (congrArg (fun x : CylFockCore q γ ↦ (A.toEnd q γ x : CylFockSpace q γ))
            hsum_tr)).trans
          ((inner_sum_eq_diag_of_offDiag_zero γ (A.toEnd q γ) T_tr (cylSegWavefn q γ b)
            fun s₁ hs₁ s₂ hs₂ _ ↦
              (inner_segWavefn_A_and_AB_eq_zero_of_kA_desert hq γ b hsep (hsep.trans hBN)
                hdes_kA.2 (hall_b s₁ hs₁) (hall_b s₂ hs₂)).1).trans
            (Finset.sum_eq_zero fun s hs ↦
              (inner_segWavefn_A_and_AB_eq_zero_of_kA_desert hq γ b hsep (hsep.trans hBN)
                hdes_kA.2 (hall_b s hs) (hall_b s hs)).1))
      have hAB0 : ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          ((A.toEnd q γ * B.toEnd q γ)
            (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ = 0 :=
        (congrArg₂ (inner ℂ) (congrArg Subtype.val hsum_tr)
          (congrArg (fun x : CylFockCore q γ ↦
            ((A.toEnd q γ * B.toEnd q γ) x : CylFockSpace q γ)) hsum_tr)).trans
          ((inner_sum_eq_diag_of_offDiag_zero γ (A.toEnd q γ * B.toEnd q γ) T_tr
            (cylSegWavefn q γ b) fun s₁ hs₁ s₂ hs₂ _ ↦
              (inner_segWavefn_A_and_AB_eq_zero_of_kA_desert hq γ b hsep (hsep.trans hBN)
                hdes_kA.2 (hall_b s₁ hs₁) (hall_b s₂ hs₂)).2).trans
            (Finset.sum_eq_zero fun s hs ↦
              (inner_segWavefn_A_and_AB_eq_zero_of_kA_desert hq γ b hsep (hsep.trans hBN)
                hdes_kA.2 (hall_b s hs) (hall_b s hs)).2))
      rw [hAB0, hA0, zero_mul, zero_mul, sub_self, norm_zero]
      exact hrhs_nn
    · rw [truncated_cov_conditioning_eq hq γ b hsep hd_large hBN hkA_lt hkB_lt hdes_kA]
      obtain ⟨hRA_mem, hRB_mem, hn_le_m⟩ := renSet_mem_and_le b hsep hd_large
      have hkA_I : kA ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.sub_le kA d, hkAB_le.trans (Nat.le_add_right kB d)⟩, hkA_lt⟩
      let termBound : ℝ :=
        2 * CA * CB * (d : ℝ) ^ 2 *
          Real.exp (cylDecayRate q γ * (q : ℝ)) *
          Real.exp (-cylDecayRate q γ * (d : ℝ) / 3) *
          ‖cylWavefn q γ b‖ ^ 4
      have hterm_nn : 0 ≤ termBound := by dsimp [termBound]; positivity
      have hterm_le : ∀ nm ∈ renSetA q b A B ×ˢ renSetB q b A B,
          ‖sliceTermA q γ b A B nm.1 * sliceTermB q γ b A B nm.2 *
              (((subBlockSq q γ b A B nm.1 nm.2 * ‖cylWavefnAB q γ b A B‖ ^ 2 -
                subBlockSq q γ b A B nm.1 N * subBlockSq q γ b A B 0 nm.2 : ℝ) : ℂ))‖ ≤
            termBound := by
        intro ⟨n, m⟩ hnm_mem
        obtain ⟨hnR, hmR⟩ := Finset.mem_product.mp hnm_mem
        obtain ⟨⟨hn_gt, _⟩, _⟩ := hRA_mem hnR
        obtain ⟨⟨_, hm_le_kB⟩, hPm⟩ := hRB_mem hmR
        have hnm : n ≤ m := hn_le_m hnR hmR
        have hm_lt_N : m < N := hm_le_kB.trans_lt hkB_lt
        have hnN : n ≤ N := hnm.trans hm_lt_N.le
        by_cases hdes_n : A.maxSupp + q + l ≤ elemBound q b n
        · have hf0 : sliceTermA q γ b A B n = 0 := by
            rw [sliceTermA, firstSliceVec_of_le q γ b A B hnN]
            exact fA_eq_zero_of_desert hq γ b hsep hn_gt hnN hkA_I hl1 hdes_n
          rw [hf0, zero_mul, zero_mul, norm_zero]
          exact hterm_nn
        · push Not at hdes_n
          have hfA_le : ‖sliceTermA q γ b A B n‖ ≤
              CA * ‖cylWavefn q γ (voidSegment b 0 n hnN)‖ ^ 2 := by
            rw [sliceTermA, firstSliceVec_of_le q γ b A B hnN, LocalObs.toEnd_def]
            let F_A := (Finset.univ.filter
                (isTruncSeg q (voidSegment b 0 n hnN) (subMonomerSet I 0 n) l)).filter
                (fun s₁ : Segmentation (n - 0) ↦ ∀ r ∈ Finset.Ioo kA n, ¬ s₁.hasBoundaryAt r)
            have h1 : ‖(coreOfSector q γ (n - 0)
                (∑ s₁ ∈ F_A, cylSegWavefn q γ (voidSegment b 0 n hnN) s₁) : CylFockSpace q γ)‖ ≤
                ‖cylWavefn q γ (voidSegment b 0 n hnN)‖ := by
              rw [coe_coreOfSector, LinearIsometry.norm_map]
              exact norm_sum_segWavefn_le hq γ _ F_A
            have h2 := hA_bound (voidSegment b 0 n hnN) F_A
            exact (norm_inner_le_norm _ _).trans
              ((mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
          have hfB_le : ‖sliceTermB q γ b A B m‖ ≤
              CB * ‖cylWavefn q γ (voidSegment b m N le_rfl)‖ ^ 2 := by
            unfold sliceTermB lastSliceVec; rw [LocalObs.toEnd_def]
            let F_B := (Finset.univ.filter
                (isTruncSeg q (voidSegment b m N le_rfl) (subMonomerSet I m N) l)).filter
                (fun s₂ : Segmentation (N - m) ↦
                  ∀ r ∈ Finset.Ioc m kB, ¬ s₂.hasBoundaryAt (r - m))
            have h1 : ‖(coreOfSector q γ (N - m)
                (cylOrbitalShift q γ (elemBound q b m) (N - m)
                  (∑ s₂ ∈ F_B, cylSegWavefn q γ (voidSegment b m N le_rfl) s₂)) :
                  CylFockSpace q γ)‖ ≤
                ‖cylWavefn q γ (voidSegment b m N le_rfl)‖ := by
              rw [coe_coreOfSector, LinearIsometry.norm_map, LinearIsometry.norm_map]
              exact norm_sum_segWavefn_le hq γ _ F_B
            have h2 := hB_bound (elemBound q b m) (voidSegment b m N le_rfl) F_B
            exact (norm_inner_le_norm _ _).trans
              ((mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
          have hfAB_le : ‖sliceTermA q γ b A B n‖ * ‖sliceTermB q γ b A B m‖ ≤
              CA * CB * ‖cylWavefn q γ b‖ ^ 2 := by
            have hout := norm_sq_cylWavefn_outer_voidSegment_le hq hnm hm_lt_N.le γ b
            calc ‖sliceTermA q γ b A B n‖ * ‖sliceTermB q γ b A B m‖
                ≤ (CA * ‖cylWavefn q γ (voidSegment b 0 n hnN)‖ ^ 2) *
                    (CB * ‖cylWavefn q γ (voidSegment b m N le_rfl)‖ ^ 2) :=
                  mul_le_mul hfA_le hfB_le (norm_nonneg _) (by positivity)
              _ = CA * CB *
                    (‖cylWavefn q γ (voidSegment b 0 n hnN)‖ ^ 2 *
                      ‖cylWavefn q γ (voidSegment b m N le_rfl)‖ ^ 2) := by ring
              _ ≤ CA * CB * ‖cylWavefn q γ b‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left hout (by positivity)
          have hswitch : |subBlockSq q γ b A B n m * ‖cylWavefnAB q γ b A B‖ ^ 2 -
                subBlockSq q γ b A B n N * subBlockSq q γ b A B 0 m| ≤
              2 * (d : ℝ) ^ 2 *
                Real.exp (cylDecayRate q γ * (q : ℝ)) *
                Real.exp (-cylDecayRate q γ * (d : ℝ) / 3) *
                ‖cylWavefn q γ b‖ ^ 2 := by
            rw [subBlockSq_of_le q γ b A B hm_lt_N.le, subBlockSq_of_le q γ b A B le_rfl,
              subBlockSq_of_le q γ b A B hm_lt_N.le]
            have h45 := abs_norm_sq_cylBlockWavefnAB_mul_sub_le hq hγ b hsep hd3
              hn_gt hnm hm_le_kB hm_lt_N
            have hgap_nat : d + 3 ≤
                (elemBound q b (m + 1) - elemBound q b n) + q + 2 * l :=
              priv_gap_nat hsep hd_eq hdes_n hPm
                (elemBound_mono q b (hnm.trans (Nat.le_succ m)))
            have hexp_gap :
                Real.exp (-cylDecayRate q γ *
                    ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) ≤
                  Real.exp (cylDecayRate q γ * (q : ℝ)) *
                    Real.exp (-cylDecayRate q γ * (d : ℝ) / 3) :=
              priv_exp_gap hγ rfl hgap_nat
            refine h45.trans ?_
            calc 2 * (d : ℝ) ^ 2 *
                    Real.exp (-cylDecayRate q γ *
                      ((elemBound q b (m + 1) - elemBound q b n : ℕ) : ℝ)) *
                    ‖cylWavefn q γ b‖ ^ 2
                ≤ 2 * (d : ℝ) ^ 2 *
                    (Real.exp (cylDecayRate q γ * (q : ℝ)) *
                      Real.exp (-cylDecayRate q γ * (d : ℝ) / 3)) *
                    ‖cylWavefn q γ b‖ ^ 2 := by gcongr
              _ = 2 * (d : ℝ) ^ 2 * Real.exp (cylDecayRate q γ * (q : ℝ)) *
                    Real.exp (-cylDecayRate q γ * (d : ℝ) / 3) * ‖cylWavefn q γ b‖ ^ 2 := by
                  ring
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc ‖sliceTermA q γ b A B n‖ * ‖sliceTermB q γ b A B m‖ *
                  |subBlockSq q γ b A B n m * ‖cylWavefnAB q γ b A B‖ ^ 2 -
                    subBlockSq q γ b A B n N * subBlockSq q γ b A B 0 m|
              ≤ (CA * CB * ‖cylWavefn q γ b‖ ^ 2) *
                  (2 * (d : ℝ) ^ 2 * Real.exp (cylDecayRate q γ * (q : ℝ)) *
                    Real.exp (-cylDecayRate q γ * (d : ℝ) / 3) * ‖cylWavefn q γ b‖ ^ 2) :=
                mul_le_mul hfAB_le hswitch (abs_nonneg _) (by positivity)
            _ = termBound := by dsimp [termBound]; ring
      have hcard_R : ((renSetA q b A B ×ˢ renSetB q b A B).card : ℝ) ≤ (d : ℝ) ^ 2 := by
        have hsubA : (renSetA q b A B).card ≤ d := by
          calc (renSetA q b A B).card ≤ (Finset.Ioc kA kB).card := Finset.card_filter_le _ _
            _ = kB - kA := Nat.card_Ioc kA kB
            _ ≤ B.minSupp - A.maxSupp := elemBlockIdx_sub_le hq b hsep.le
            _ = d := hd_eq.symm
        have hsubB : (renSetB q b A B).card ≤ d := by
          calc (renSetB q b A B).card ≤ (Finset.Ioc kA kB).card := Finset.card_filter_le _ _
            _ = kB - kA := Nat.card_Ioc kA kB
            _ ≤ B.minSupp - A.maxSupp := elemBlockIdx_sub_le hq b hsep.le
            _ = d := hd_eq.symm
        rw [Finset.card_product]
        have hmul : (renSetA q b A B).card * (renSetB q b A B).card ≤ d * d :=
          Nat.mul_le_mul hsubA hsubB
        simpa [sq] using (Nat.cast_le (α := ℝ).mpr hmul)
      calc ‖∑ nm ∈ renSetA q b A B ×ˢ renSetB q b A B,
              sliceTermA q γ b A B nm.1 * sliceTermB q γ b A B nm.2 *
                (((subBlockSq q γ b A B nm.1 nm.2 * ‖cylWavefnAB q γ b A B‖ ^ 2 -
                  subBlockSq q γ b A B nm.1 N * subBlockSq q γ b A B 0 nm.2 : ℝ) : ℂ))‖
          ≤ ∑ nm ∈ renSetA q b A B ×ˢ renSetB q b A B,
              ‖sliceTermA q γ b A B nm.1 * sliceTermB q γ b A B nm.2 *
                (((subBlockSq q γ b A B nm.1 nm.2 * ‖cylWavefnAB q γ b A B‖ ^ 2 -
                  subBlockSq q γ b A B nm.1 N * subBlockSq q γ b A B 0 nm.2 : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _nm ∈ renSetA q b A B ×ˢ renSetB q b A B, termBound :=
            Finset.sum_le_sum hterm_le
        _ = ((renSetA q b A B ×ˢ renSetB q b A B).card : ℝ) * termBound := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) ^ 2 * termBound := mul_le_mul_of_nonneg_right hcard_R hterm_nn
        _ = 2 * CA * CB * (d : ℝ) ^ 4 *
              Real.exp (cylDecayRate q γ * (q : ℝ)) *
              Real.exp (-cylDecayRate q γ * (d : ℝ) / 3) *
              ‖cylWavefn q γ b‖ ^ 4 := by dsimp [termBound]; ring

/-- Proposition 4.6 (`prop:exponential clustering truncated`, `FQHS_as_MPS_Arxiv.tex`,
lines 1983--2020), sharp `(q, γ)`-independent covariance bound for all `1 ≤ q`: when
`3 * q + 9 ≤ obsDist A B`,
`‖⟪Ψ^{(AB)}, (A B) Ψ^{(AB)}⟫ * ‖Ψ^{(AB)}‖² - ⟪Ψ^{(AB)}, A Ψ^{(AB)}⟫ * ⟪Ψ^{(AB)}, B Ψ^{(AB)}⟫‖ ≤
  2 * obsWordConst A.wordLen * obsWordConst B.wordLen * d_{AB}^4 * exp(C_q(γ) q) *
    exp(-C_q(γ) d_{AB} / 3) * ‖Ψ_{b,N}‖^4`. -/
theorem abs_truncated_cov_cylWavefnAB_le {q N : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) (hd_large : 3 * q + 9 ≤ obsDist A B) :
    ‖⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          ((A.toEnd q γ * B.toEnd q γ)
            (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
        ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) -
      ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
        ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ‖ ≤
      2 * obsWordConst A.wordLen * obsWordConst B.wordLen * (obsDist A B : ℝ) ^ 4 *
        Real.exp (cylDecayRate q γ * (q : ℝ)) *
        Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
        ‖cylWavefn q γ b‖ ^ 4 :=
  abs_truncated_cov_of_word_bounds hq hγ b hsep hd_large
    (obsWordConst_pos A.wordLen).le (obsWordConst_pos B.wordLen).le
    (fun b₀ F ↦ (norm_word_sum_segWavefn_le hq hγ b₀ F _ _).trans
      (mul_le_mul_of_nonneg_right (wordNormConst_le_obsWordConst A.wordLen_def.ge)
        (norm_nonneg _)))
    (fun S _ b₀ F ↦ (norm_word_shift_sum_segWavefn_le hq hγ S b₀ F _ _).trans
      (mul_le_mul_of_nonneg_right (wordNormConst_le_obsWordConst B.wordLen_def.ge)
        (norm_nonneg _)))

/-- Fermionic (`Odd q`) refinement of Proposition 4.6 with universal observable-independent
prefactor `2`. -/
theorem abs_truncated_cov_cylWavefnAB_le_of_odd {q N : ℕ} (hq : 1 ≤ q) (hodd : Odd q)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) (hd_large : 3 * q + 9 ≤ obsDist A B) :
    ‖⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          ((A.toEnd q γ * B.toEnd q γ)
            (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
        ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) -
      ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
        ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
          (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ‖ ≤
      2 * (obsDist A B : ℝ) ^ 4 *
        Real.exp (cylDecayRate q γ * (q : ℝ)) *
        Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
        ‖cylWavefn q γ b‖ ^ 4 := by
  simpa only [mul_one] using
    abs_truncated_cov_of_word_bounds hq hγ b hsep hd_large zero_le_one zero_le_one
      (fun b₀ F ↦ by
        rw [one_mul]
        exact (norm_cylCreateList_annihilList_coreOfSector_le_of_odd hodd γ _ _ _ _).trans
          (norm_sum_segWavefn_le hq γ b₀ F))
      (fun S _ b₀ F ↦ by
        rw [one_mul]
        refine (norm_cylCreateList_annihilList_coreOfSector_le_of_odd hodd γ _ _ _ _).trans ?_
        rw [LinearIsometry.norm_map]
        exact norm_sum_segWavefn_le hq γ b₀ F)

/-- Proposition 4.6 (`prop:exponential clustering truncated`, `FQHS_as_MPS_Arxiv.tex`,
lines 1983--2020), truncated-norm covariance form (`L1999`) with constant `C` depending ONLY on the
multiset support cardinalities `A.wordLen` and `B.wordLen` (`d_{AB} ≥ d_q(γ)`). -/
theorem prop_exponential_clustering_truncated {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ {N : ℕ} (b : OrdPartition N) {A B : LocalObs},
      A.maxSupp < B.minSupp → d₀ ≤ obsDist A B →
      ‖⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
            ((A.toEnd q γ * B.toEnd q γ)
              (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
          ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) -
        ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
            (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
          ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
            (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ‖ ≤
        (2 * obsWordConst A.wordLen * obsWordConst B.wordLen) *
          (obsDist A B : ℝ) ^ 4 *
          Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3 +
            2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3)) *
          ‖cylWavefn q γ b‖ ^ 4 := by
  let d₀ : ℕ := max (3 * q + 9) (Nat.ceil (3 * (cylDecayRate q γ * (q : ℝ)) ^ 2 / 2) + 1)
  refine ⟨d₀, lt_of_lt_of_le (by omega) (le_max_left _ _), fun {N} b {A B} hsep hd ↦ ?_⟩
  have hd1 : 3 * q + 9 ≤ obsDist A B := (le_max_left _ _).trans hd
  have hd2 : 3 * (cylDecayRate q γ * (q : ℝ)) ^ 2 / 2 ≤ (obsDist A B : ℝ) := by
    have hceil := Nat.le_ceil (3 * (cylDecayRate q γ * (q : ℝ)) ^ 2 / 2)
    have hnat : Nat.ceil (3 * (cylDecayRate q γ * (q : ℝ)) ^ 2 / 2) + 1 ≤ obsDist A B :=
      (le_max_right _ _).trans hd
    have hR : (Nat.ceil (3 * (cylDecayRate q γ * (q : ℝ)) ^ 2 / 2) : ℝ) + 1 ≤
        (obsDist A B : ℝ) := by exact_mod_cast hnat
    linarith
  have hq_sub : cylDecayRate q γ * (q : ℝ) ≤
      2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3) := by
    have hsq : (cylDecayRate q γ * (q : ℝ)) ^ 2 ≤ 2 * (obsDist A B : ℝ) / 3 := by linarith
    have hrt : cylDecayRate q γ * (q : ℝ) ≤ Real.sqrt (2 * (obsDist A B : ℝ) / 3) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ cylDecayRate q γ * (q : ℝ))]
      exact Real.sqrt_le_sqrt hsq
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [Real.sqrt_nonneg (2 * (obsDist A B : ℝ) / 3)]
  refine (abs_truncated_cov_cylWavefnAB_le hq hγ b hsep hd1).trans ?_
  have hexp : Real.exp (cylDecayRate q γ * (q : ℝ)) *
        Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) ≤
      Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3 +
        2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; linarith
  have hCA := obsWordConst_pos A.wordLen
  have hCB := obsWordConst_pos B.wordLen
  calc 2 * obsWordConst A.wordLen * obsWordConst B.wordLen * (obsDist A B : ℝ) ^ 4 *
          Real.exp (cylDecayRate q γ * (q : ℝ)) *
          Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
          ‖cylWavefn q γ b‖ ^ 4
      = (2 * obsWordConst A.wordLen * obsWordConst B.wordLen) * (obsDist A B : ℝ) ^ 4 *
          (Real.exp (cylDecayRate q γ * (q : ℝ)) *
            Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3)) *
          ‖cylWavefn q γ b‖ ^ 4 := by ring
    _ ≤ (2 * obsWordConst A.wordLen * obsWordConst B.wordLen) * (obsDist A B : ℝ) ^ 4 *
          Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3 +
            2 * Real.pi * Real.sqrt (2 * (obsDist A B : ℝ) / 3)) *
          ‖cylWavefn q γ b‖ ^ 4 := by gcongr

/-- Companion `eq:clustertrunc` (`L1987`) bound with `‖Ψ_{b,N}‖²` in place of `‖Ψ_{b,N}^{(AB)}‖²`
(using orthogonality `‖Ψ_{b,N}‖² - ‖Ψ_{b,N}^{(AB)}‖² = ‖Ψ_{b,N} - Ψ_{b,N}^{(AB)}‖²` and
Corollary 4.3). -/
theorem prop_exponential_clustering_truncated_untruncNorm {q : ℕ} (hq : 1 ≤ q)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) :
    ∃ K > 0, ∀ {N : ℕ} (b : OrdPartition N) {A B : LocalObs},
      A.maxSupp < B.minSupp → 3 * q + 9 ≤ obsDist A B →
      ‖⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
            ((A.toEnd q γ * B.toEnd q γ)
              (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
          ((‖cylWavefn q γ b‖ ^ 2 : ℝ) : ℂ) -
        ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
            (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ *
          ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
            (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ‖ ≤
        K * obsWordConst (A.wordLen + B.wordLen) * obsWordConst A.wordLen *
          obsWordConst B.wordLen * (obsDist A B : ℝ) ^ 4 *
          Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
          ‖cylWavefn q γ b‖ ^ 4 := by
  obtain ⟨C43, hC43_pos, hC43⟩ := norm_cylWavefn_sub_cylWavefnAB_le hq hγ
  let K := 2 * Real.exp (cylDecayRate q γ * (q : ℝ)) + C43 ^ 2
  refine ⟨K, by positivity, fun {N} b {A B} hsep hd ↦ ?_⟩
  obtain ⟨zAB, hzAB⟩ :
      ∃ z, z = ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
        ((A.toEnd q γ * B.toEnd q γ)
          (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ := ⟨_, rfl⟩
  obtain ⟨zA, hzA⟩ :
      ∃ z, z = ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
        (A.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ := ⟨_, rfl⟩
  obtain ⟨zB, hzB⟩ :
      ∃ z, z = ⟪(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ),
        (B.toEnd q γ (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)⟫_ℂ := ⟨_, rfl⟩
  rw [← hzAB, ← hzA, ← hzB]
  have hsplit : zAB * ((‖cylWavefn q γ b‖ ^ 2 : ℝ) : ℂ) - zA * zB =
      (zAB * ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) - zA * zB) +
        zAB * (((‖cylWavefn q γ b‖ ^ 2 - ‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast; ring
  have hcov := abs_truncated_cov_cylWavefnAB_le hq hγ b hsep hd
  rw [← hzAB, ← hzA, ← hzB] at hcov
  have hzAB_le : ‖zAB‖ ≤ obsWordConst (A.wordLen + B.wordLen) * ‖cylWavefn q γ b‖ ^ 2 := by
    rw [hzAB, LocalObs.toEnd_mul_of_maxSupp_lt_minSupp q γ hsep, LinearMap.smul_apply,
      Submodule.coe_smul, inner_smul_right, norm_mul,
      show ‖(-1 : ℂ) ^ (q * (A.annihilList.length * B.createList.length))‖ = 1 by simp, one_mul,
      LocalObs.toEnd_def]
    have h1 : ‖(coreOfSector q γ N (cylWavefnAB q γ b A B) : CylFockSpace q γ)‖ ≤
        ‖cylWavefn q γ b‖ := by
      rw [coe_coreOfSector, LinearIsometry.norm_map]; exact norm_cylTruncWavefn_le hq γ b _ _
    have h2 : ‖((cylCreateList q γ (A.normalProd B).createList *
          cylAnnihilList q γ (A.normalProd B).annihilList)
          (coreOfSector q γ N (cylWavefnAB q γ b A B)) : CylFockSpace q γ)‖ ≤
        obsWordConst (A.wordLen + B.wordLen) * ‖cylWavefn q γ b‖ :=
      (norm_word_cylTruncWavefn_le hq hγ b _ _ _ _).trans
        (mul_le_mul_of_nonneg_right
          (wordNormConst_le_obsWordConst
            (by simpa [LocalObs.wordLen_def] using (A.wordLen_normalProd B).le))
          (norm_nonneg _))
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  have hpyth : ‖cylWavefn q γ b‖ ^ 2 - ‖cylWavefnAB q γ b A B‖ ^ 2 =
      ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ^ 2 := by
    have hdiff_eq : cylWavefn q γ b - cylWavefnAB q γ b A B =
        ∑ seg ∈ Finset.univ.filter
            (fun s : Segmentation N ↦
              ¬ isTruncSeg q b (truncIntervalAB q b A B) (obsDist A B / 3) s),
          cylSegWavefn q γ b seg := by
      rw [cylWavefnAB_def, cylWavefnABWith_def, cylTruncWavefn_def,
        cylWavefn_eq_sum_segWavefn hq γ b,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (isTruncSeg q b (truncIntervalAB q b A B) (obsDist A B / 3)),
        add_sub_cancel_left]
    rw [hdiff_eq, norm_sq_sum_orthogonal_finset _ _
        (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne),
      cylWavefnAB_def, cylWavefnABWith_def, norm_sq_cylTruncWavefn hq,
      norm_sq_cylWavefn_eq_sum_segWavefn hq γ b,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (isTruncSeg q b (truncIntervalAB q b A B) (obsDist A B / 3)),
      add_sub_cancel_left]
  have hsq_diff : |‖cylWavefn q γ b‖ ^ 2 - ‖cylWavefnAB q γ b A B‖ ^ 2| ≤
      C43 ^ 2 * (obsDist A B : ℝ) ^ 4 *
        Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) * ‖cylWavefn q γ b‖ ^ 2 := by
    rw [hpyth, abs_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hC43 b hsep) 2
    have hd_ge1 : (1 : ℝ) ≤ (obsDist A B : ℝ) := by exact_mod_cast (show 1 ≤ obsDist A B by omega)
    have hrpow_sq : ((obsDist A B : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (obsDist A B : ℝ) ^ 4 := by
      have h3 : ((obsDist A B : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (obsDist A B : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity),
          show ((3 : ℝ) / 2) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h3]
      exact pow_le_pow_right₀ hd_ge1 (by decide : 3 ≤ 4)
    have hexp_sq : Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 6) ^ 2 =
        Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine hsq.trans ?_
    calc (C43 * (obsDist A B : ℝ) ^ ((3 : ℝ) / 2) *
            Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 6) * ‖cylWavefn q γ b‖) ^ 2
        = C43 ^ 2 * ((obsDist A B : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 *
            Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 6) ^ 2 *
            ‖cylWavefn q γ b‖ ^ 2 := by ring
      _ ≤ C43 ^ 2 * (obsDist A B : ℝ) ^ 4 *
            Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
            ‖cylWavefn q γ b‖ ^ 2 := by rw [hexp_sq]; gcongr
  have h1_AB := one_le_obsWordConst (A.wordLen + B.wordLen)
  have h1_A := one_le_obsWordConst A.wordLen
  have h1_B := one_le_obsWordConst B.wordLen
  have hcov' : ‖zAB * ((‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ) - zA * zB‖ ≤
      2 * Real.exp (cylDecayRate q γ * (q : ℝ)) *
        obsWordConst (A.wordLen + B.wordLen) * obsWordConst A.wordLen * obsWordConst B.wordLen *
        (obsDist A B : ℝ) ^ 4 * Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
        ‖cylWavefn q γ b‖ ^ 4 := by
    refine hcov.trans ?_
    calc 2 * obsWordConst A.wordLen * obsWordConst B.wordLen * (obsDist A B : ℝ) ^ 4 *
            Real.exp (cylDecayRate q γ * (q : ℝ)) *
            Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) * ‖cylWavefn q γ b‖ ^ 4
        = 1 * (2 * Real.exp (cylDecayRate q γ * (q : ℝ)) *
            obsWordConst A.wordLen * obsWordConst B.wordLen *
            (obsDist A B : ℝ) ^ 4 * Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
            ‖cylWavefn q γ b‖ ^ 4) := by ring
      _ ≤ obsWordConst (A.wordLen + B.wordLen) *
            (2 * Real.exp (cylDecayRate q γ * (q : ℝ)) *
              obsWordConst A.wordLen * obsWordConst B.wordLen *
              (obsDist A B : ℝ) ^ 4 * Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) *
              ‖cylWavefn q γ b‖ ^ 4) :=
          mul_le_mul_of_nonneg_right h1_AB (by positivity)
      _ = _ := by ring
  have hrem : ‖zAB * (((‖cylWavefn q γ b‖ ^ 2 - ‖cylWavefnAB q γ b A B‖ ^ 2 : ℝ) : ℂ))‖ ≤
      C43 ^ 2 * obsWordConst (A.wordLen + B.wordLen) * obsWordConst A.wordLen *
        obsWordConst B.wordLen * (obsDist A B : ℝ) ^ 4 *
        Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) * ‖cylWavefn q γ b‖ ^ 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod1 : (1 : ℝ) ≤ obsWordConst A.wordLen * obsWordConst B.wordLen :=
      one_le_mul_of_one_le_of_one_le h1_A h1_B
    calc ‖zAB‖ * |‖cylWavefn q γ b‖ ^ 2 - ‖cylWavefnAB q γ b A B‖ ^ 2|
        ≤ (obsWordConst (A.wordLen + B.wordLen) * ‖cylWavefn q γ b‖ ^ 2) *
            (C43 ^ 2 * (obsDist A B : ℝ) ^ 4 *
              Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) * ‖cylWavefn q γ b‖ ^ 2) :=
          mul_le_mul hzAB_le hsq_diff (abs_nonneg _) (by positivity)
      _ = 1 * (C43 ^ 2 * obsWordConst (A.wordLen + B.wordLen) * (obsDist A B : ℝ) ^ 4 *
            Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) * ‖cylWavefn q γ b‖ ^ 4) := by
          ring
      _ ≤ (obsWordConst A.wordLen * obsWordConst B.wordLen) *
            (C43 ^ 2 * obsWordConst (A.wordLen + B.wordLen) * (obsDist A B : ℝ) ^ 4 *
              Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 3) * ‖cylWavefn q γ b‖ ^ 4) :=
          mul_le_mul_of_nonneg_right hprod1 (by positivity)
      _ = _ := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hcov' hrem).trans_eq (by dsimp [K]; ring))

end Proposition46

end Papers.arxiv_2601_12165

end
