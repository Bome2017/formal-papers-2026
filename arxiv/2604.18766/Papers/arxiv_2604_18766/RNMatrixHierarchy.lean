module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo E. Coniglio, Rafael Ongaratto, "A
   taxonomy for controlling (in)consistency", arXiv:2604.18766,
   https://arxiv.org/abs/2604.18766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18766.BasicLCC
public import Papers.arxiv_2604_18766.Semantics
public import Papers.arxiv_2604_18766.Syntax

/-!
# Uniform RNmatrix Semantics and Fixed Point Theorem for the $L_n^k$ Hierarchy

This module formalizes the section *Pragmatics and Controlled Consistency* of Coniglio and
Ongaratto (`arXiv:2604.18766`): validity of $(\mathrm{cc}^n)$ in $\mathcal{R}_n^0$, soundness
and completeness of $L_n^k$ with respect to the uniform 3-valued RNmatrices $\mathcal{R}_n^k$,
the induction theorem $\vdash_{L_n^k} \circ^j \alpha \leftrightarrow \circ^j \neg\alpha$, and
the Fixed Point Theorem $L_n^{n+1} = L_n^m$ for all $m \ge n + 2$.

## Main results

* `rnMatrixRn0_valid_ccn`: $\vDash_{\mathcal{R}_n^0} \circ^{n+2}\alpha$.
* `canonicalSnapshot2_mem_rnMatrixRn0` (Theorem `\label{completenessL2}`): a maximal non-trivial
  set in $L_n^0$ induces a valuation in $\mathcal{F}_n^0$.
* `rnMatrixRn2_valid_ip1`: $\vDash_{\mathcal{R}_n^2} \neg\circ\neg\alpha \leftrightarrow
  \neg\circ\alpha$.
* `soundness_Lnk_strong`, `soundness_Lnk`: soundness of $L_n^k$ with respect to
  $\mathcal{R}_n^k$.
* `theorem_savior` (Theorem `\label{theorem_savior}`): for $1 \le j \le k$,
  $\vdash_{L_n^k} \circ^j\alpha \leftrightarrow \circ^j\neg\alpha$.
* `completeness_Lnk_strong`, `completeness_Lnk`: completeness of $L_n^k$ with respect to
  $\mathcal{R}_n^k$.
* `neg_circIter_explodes`: for $m \ge n + 2$, $\neg\circ^m\alpha \vdash_{L_n^{n+1}} \beta$.
* `coro_fixpoint` (Corollary `\label{coro:fixpoint}`): for $m \ge n + 2$,
  $\vdash_{L_n^{n+1}} \neg\circ^m\neg\alpha \leftrightarrow \neg\circ^m\alpha$.
* `fixed_point_theorem` (Fixed Point Theorem): for $m \ge n + 2$, $L_n^{n+1} = L_n^m$.
-/

public section

namespace Papers.arxiv_2604_18766

universe u

variable {Atom : Type u}

/-! ### Validity of $(\mathrm{cc}^n)$ and Soundness of $L_n^k$ -/

/-- Helper: any $\mathcal{M}_0$-valuation satisfying $(vCc^n)$ evaluates $\circ^{n+2}\alpha$
to $T$. -/
theorem val_circIter_add_two_eq_T {n : ℕ} {h : Formula Atom → Snapshot2}
    (hv : IsNMatrixVal nmatrixM0 h) (hcc : SatisfiesVCc n h) (α : Formula Atom) :
    h (Formula.circIter (n + 2) α) = .T := by
  have hstep1 : h (Formula.circIter (n + 1) α) = .T ∨ h (Formula.circIter (n + 1) α) = .F := by
    rcases Snapshot2.eq_T_or_t_or_F (h (Formula.circIter n α)) with hT | ht | hF
    · exact Or.inl (hcc α (Or.inl hT))
    · right
      have hc : (h (Formula.circIter (n + 1) α)).val =
          !((h (Formula.circIter n α)).val && (h (Formula.circIter n α)).negVal) :=
        hv.map_circ (Formula.circIter n α)
      rw [ht] at hc
      rcases Snapshot2.eq_T_or_t_or_F (h (Formula.circIter (n + 1) α)) with h1 | h2 | h3
      · rw [h1] at hc; exact absurd hc (by decide)
      · rw [h2] at hc; exact absurd hc (by decide)
      · exact h3
    · exact Or.inl (hcc α (Or.inr hF))
  have hshift1 : Formula.circIter (n + 1) α = Formula.circIter n (.circ α) :=
    Formula.circIter_succ_right n α
  have hshift2 : Formula.circIter (n + 2) α = Formula.circIter (n + 1) (.circ α) :=
    Formula.circIter_succ_right (n + 1) α
  rw [hshift1] at hstep1
  rw [hshift2]
  exact hcc (.circ α) hstep1

/-- Theorem (Section *Pragmatics and Controlled Consistency*):
$\vDash_{\mathcal{R}_n^0} \circ^{n+2}\alpha$. -/
theorem rnMatrixRn0_valid_ccn (n : ℕ) (α : Formula Atom) :
    RNMatrixEntails (rnMatrixRn0 Atom n) (∅ : Set (Formula Atom)) (Formula.circIter (n + 2) α) := by
  intro h hh _
  rw [val_circIter_add_two_eq_T hh.1 hh.2 α]
  rfl

/-- Helper: in any $\mathcal{M}_1$-valuation, `SatisfiesVIp j` validates axiom $(\mathrm{ip}^j)$
$\neg\circ^j\neg\alpha \leftrightarrow \neg\circ^j\alpha$. -/
theorem nmatrixM1_valid_ip_of_vip {j : ℕ} {h : Formula Atom → Snapshot2}
    (hv : IsNMatrixVal nmatrixM1 h) (hvp : SatisfiesVIp j h) (α : Formula Atom) :
    h (Formula.iff (.neg (Formula.circIter j (.neg α))) (.neg (Formula.circIter j α))) ∈ D0 := by
  have heq_circ : h (Formula.circIter j (.neg α)) = h (Formula.circIter j α) := (hvp α).symm
  have hn1 : h (.neg (Formula.circIter j (.neg α))) =
      Snapshot2.negDet (h (Formula.circIter j (.neg α))) := hv.map_neg _
  have hn2 : h (.neg (Formula.circIter j α)) =
      Snapshot2.negDet (h (Formula.circIter j α)) := hv.map_neg _
  have heq : h (.neg (Formula.circIter j (.neg α))) = h (.neg (Formula.circIter j α)) := by
    rw [hn1, hn2, heq_circ]
  have hand : (h (Formula.iff (.neg (Formula.circIter j (.neg α)))
      (.neg (Formula.circIter j α)))).val =
      ((h (.imp (.neg (Formula.circIter j (.neg α))) (.neg (Formula.circIter j α)))).val &&
       (h (.imp (.neg (Formula.circIter j α)) (.neg (Formula.circIter j (.neg α))))).val) :=
    hv.map_and _ _
  have himp1 : (h (.imp (.neg (Formula.circIter j (.neg α))) (.neg (Formula.circIter j α)))).val =
      boolImp (h (.neg (Formula.circIter j (.neg α)))).val (h (.neg (Formula.circIter j α))).val :=
    hv.map_imp _ _
  have himp2 : (h (.imp (.neg (Formula.circIter j α)) (.neg (Formula.circIter j (.neg α))))).val =
      boolImp (h (.neg (Formula.circIter j α))).val (h (.neg (Formula.circIter j (.neg α)))).val :=
    hv.map_imp _ _
  change (h (Formula.iff _ _)).val = true
  rw [hand, himp1, himp2, heq]
  cases (h (.neg (Formula.circIter j α))).val <;> rfl

/-- Theorem (Section *Pragmatics and Controlled Consistency*):
$\vDash_{\mathcal{R}_n^2} \neg\circ\neg\alpha \leftrightarrow \neg\circ\alpha$. -/
theorem rnMatrixRn2_valid_ip1 (n : ℕ) (α : Formula Atom) :
    RNMatrixEntails (rnMatrixRn2 Atom n) (∅ : Set (Formula Atom))
      (Formula.iff (.neg (.circ (.neg α))) (.neg (.circ α))) := by
  intro h hh _
  exact nmatrixM1_valid_ip_of_vip hh.1 hh.2.2 α

/-- Strong soundness of $L_n^k$ with respect to $\mathcal{R}_n^k$ for all $n, k \in \mathbb{N}$:
$\Gamma \vdash_{L_n^k} \alpha \implies \Gamma \vDash_{\mathcal{R}_n^k} \alpha$. -/
theorem soundness_Lnk_strong (n k : ℕ) {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : HilbertDeriv (LnkAx n k) Γ α) :
    RNMatrixEntails (rnMatrixRnk Atom n k) Γ α := by
  cases k with
  | zero =>
    refine RNMatrix.soundness_of_axioms (fun _ _ _ => mp_preserves_D0) ?_ h
    intro φ hφ v hv
    rcases hφ with hmb | hcc
    · exact nmatrixM0_valid_mbCciw hv.1 hmb
    · rcases hcc with ⟨β, rfl⟩
      rw [val_circIter_add_two_eq_T hv.1 hv.2 β]
      rfl
  | succ k =>
    refine RNMatrix.soundness_of_axioms (fun _ _ _ => mp_preserves_D0) ?_ h
    intro φ hφ v hv
    rcases hφ with ((hmb | hcc) | hdn) | hip
    · exact nmatrixM0_valid_mbCciw hv.1.of_M1_to_M0 hmb
    · rcases hcc with ⟨β, rfl⟩
      rw [val_circIter_add_two_eq_T hv.1.of_M1_to_M0 hv.2.1 β]
      rfl
    · rcases hdn with ⟨β, rfl⟩
      have hn1 : v (.neg β) = Snapshot2.negDet (v β) := hv.1.map_neg β
      have hn2 : v (.neg (.neg β)) = Snapshot2.negDet (v (.neg β)) := hv.1.map_neg (.neg β)
      have heq : v (.neg (.neg β)) = v β := by rw [hn2, hn1, Snapshot2.negDet_negDet]
      have hand : (v (Formula.iff (.neg (.neg β)) β)).val =
          ((v (.imp (.neg (.neg β)) β)).val && (v (.imp β (.neg (.neg β)))).val) :=
        hv.1.map_and _ _
      have himp1 : (v (.imp (.neg (.neg β)) β)).val =
          boolImp (v (.neg (.neg β))).val (v β).val := hv.1.map_imp _ _
      have himp2 : (v (.imp β (.neg (.neg β)))).val =
          boolImp (v β).val (v (.neg (.neg β))).val := hv.1.map_imp _ _
      change (v (Formula.iff (.neg (.neg β)) β)).val = true
      rw [hand, himp1, himp2, heq]
      cases (v β).val <;> rfl
    · rcases Set.mem_iUnion₂.mp hip with ⟨j, hj, ⟨β, rfl⟩⟩
      simp only [Set.mem_Ico] at hj
      exact nmatrixM1_valid_ip_of_vip hv.1 (hv.2.2 j hj.1 hj.2) β

/-- Theorem `(Soundness of L_n^k)`: $\vdash_{L_n^k} \alpha \implies \vDash_{\mathcal{R}_n^k}
\alpha$. -/
theorem soundness_Lnk (n k : ℕ) {α : Formula Atom}
    (h : HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom)) α) :
    RNMatrixEntails (rnMatrixRnk Atom n k) (∅ : Set (Formula Atom)) α :=
  soundness_Lnk_strong n k h

/-! ### Completeness of $L_n^0$, Theorem `\label{theorem_savior}`, and Completeness of $L_n^k$ -/

/-- Shared RNmatrix restriction proof: for any axiomatic extension `Ax` of $L_n^0$, the canonical
3-valued valuation induced by a maximal non-trivial set satisfies $(vCc^n)$. -/
theorem canonicalSnapshot2_satisfiesVCc {n : ℕ} {Ax : Set (Formula Atom)}
    (hAx : LnkAx n 0 ⊆ Ax) {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv Ax) Δ α) :
    SatisfiesVCc n
      (canonicalSnapshot2 (mbCAx_subset_mbCciwAx.trans (Set.subset_union_left.trans hAx)) hM) := by
  have hmbCciw : mbCciwAx ⊆ Ax := Set.subset_union_left.trans hAx
  have hmbC : mbCAx ⊆ Ax := mbCAx_subset_mbCciwAx.trans hmbCciw
  intro β hTF
  have hnot_both : ¬ (Formula.circIter n β ∈ Δ ∧ .neg (Formula.circIter n β) ∈ Δ) := by
    rintro ⟨h1, h2⟩
    have ht : canonicalSnapshot2 hmbC hM (Formula.circIter n β) = .t :=
      (canonicalSnapshot2_eq_t_iff hmbC hM _).mpr ⟨h1, h2⟩
    rcases hTF with hT | hF
    · rw [hT] at ht
      exact Bool.false_ne_true (congrArg Snapshot2.negVal ht)
    · rw [hF] at ht
      exact Bool.false_ne_true (congrArg Snapshot2.val ht)
  have hc1 : Formula.circIter (n + 1) β ∈ Δ := by
    rw [Formula.circIter_succ]
    apply (maximalNonTrivial_mem_circ_iff hmbCciw hM (Formula.circIter n β)).mpr
    by_cases h1 : Formula.circIter n β ∈ Δ
    · exact Or.inr (fun h2 => hnot_both ⟨h1, h2⟩)
    · exact Or.inl h1
  have hcc : Formula.circIter (n + 2) β ∈ Δ :=
    maximalNonTrivial_mem_of_deriv hM (.ax (hAx (Or.inr ⟨β, rfl⟩)))
  have hnc1 : .neg (Formula.circIter (n + 1) β) ∉ Δ := by
    intro hneg
    have hcirc2 := (maximalNonTrivial_mem_circ_iff hmbCciw hM (Formula.circIter (n + 1) β)).mp hcc
    rcases hcirc2 with h1 | h2
    · exact h1 hc1
    · exact h2 hneg
  exact (canonicalSnapshot2_eq_T_iff hmbC hM (Formula.circIter (n + 1) β)).mpr ⟨hc1, hnc1⟩

/-- Theorem `\label{completenessL2}`: let $\Delta$ be maximal non-trivial with respect to $\alpha$
in $L_n^0$. Then the canonical 3-valued mapping $\vartheta : \mathcal{L}_\Sigma \to \{T, t, F\}$
belongs to $\mathcal{F}_n^0$. -/
theorem canonicalSnapshot2_mem_rnMatrixRn0 (n : ℕ) {Δ : Set (Formula Atom)} {α : Formula Atom}
    (hM : IsMaximalNonTrivial (HilbertDeriv (LnkAx n 0)) Δ α) :
    canonicalSnapshot2 (mbCAx_subset_mbCciwAx.trans (mbCciwAx_subset_LnkAx n 0)) hM ∈
      (rnMatrixRn0 Atom n).restricted :=
  ⟨canonicalSnapshot2_isNMatrixVal_M0 (mbCciwAx_subset_LnkAx n 0) hM,
    canonicalSnapshot2_satisfiesVCc Set.Subset.rfl hM⟩

/-- Theorem `\label{theorem_savior}`: let $1 \le j \le k$. Then
$\vdash_{L_n^k} \circ^j\alpha \leftrightarrow \circ^j\neg\alpha$. -/
theorem theorem_savior (n : ℕ) {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (α : Formula Atom) :
    HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom))
      (Formula.iff (Formula.circIter j α) (Formula.circIter j (.neg α))) := by
  have hmb : (mbCciwAx : Set (Formula Atom)) ⊆ LnkAx n k := mbCciwAx_subset_LnkAx n k
  have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ LnkAx n k := CPLPlusAx_subset_LnkAx n k
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      -- Base case j = 1: use (dn) ¬¬α ↔ α
      have hdn : HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom))
          (Formula.iff (.neg (.neg α)) α) :=
        .ax (DnAx_subset_LnkAx (le_trans hj1 hjk) ⟨α, rfl⟩)
      have hrefl : HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom))
          (Formula.iff (.neg α) (.neg α)) :=
        hilbertDeriv_iff_intro hCPL (hilbertDeriv_imp_self hCPL _) (hilbertDeriv_imp_self hCPL _)
      have h1 : HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom))
          (Formula.iff (.and α (.neg α)) (.and (.neg α) α)) :=
        hilbertDeriv_and_comm hCPL α (.neg α)
      have h2 : HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom))
          (Formula.iff (.and (.neg α) α) (.and (.neg α) (.neg (.neg α)))) :=
        hilbertDeriv_and_congr hCPL hrefl (hilbertDeriv_iff_symm hCPL hdn)
      have hconj : HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom))
          (Formula.iff (.and α (.neg α)) (.and (.neg α) (.neg (.neg α)))) :=
        hilbertDeriv_iff_trans hCPL h1 h2
      have hsneg := mbCciw_strongNeg_congr hmb hconj
      exact hilbertDeriv_iff_trans hCPL
        (hilbertDeriv_iff_trans hCPL
          (mbCciw_circ_iff_strongNeg_contradiction hmb α) hsneg)
        (hilbertDeriv_iff_symm hCPL (mbCciw_circ_iff_strongNeg_contradiction hmb (.neg α)))
    | succ j =>
      -- Inductive step from j + 1 to j + 2 using (ip^{j+1})
      have hj_ih : HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom))
          (Formula.iff (Formula.circIter (j + 1) α) (Formula.circIter (j + 1) (.neg α))) :=
        ih (Nat.succ_le_succ (Nat.zero_le j)) (Nat.le_of_succ_le hjk)
      have hip : HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom))
          (Formula.iff (.neg (Formula.circIter (j + 1) (.neg α)))
            (.neg (Formula.circIter (j + 1) α))) :=
        .ax (IpAx_subset_LnkAx (Nat.succ_le_succ (Nat.zero_le j)) (Nat.lt_of_succ_le hjk) ⟨α, rfl⟩)
      have hconj : HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom))
          (Formula.iff
            (.and (Formula.circIter (j + 1) α) (.neg (Formula.circIter (j + 1) α)))
            (.and (Formula.circIter (j + 1) (.neg α))
              (.neg (Formula.circIter (j + 1) (.neg α))))) :=
        hilbertDeriv_and_congr hCPL hj_ih (hilbertDeriv_iff_symm hCPL hip)
      have hsneg := mbCciw_strongNeg_congr hmb hconj
      exact hilbertDeriv_iff_trans hCPL
        (hilbertDeriv_iff_trans hCPL
          (mbCciw_circ_iff_strongNeg_contradiction hmb (Formula.circIter (j + 1) α)) hsneg)
        (hilbertDeriv_iff_symm hCPL
          (mbCciw_circ_iff_strongNeg_contradiction hmb (Formula.circIter (j + 1) (.neg α))))

/-- Strong completeness of $L_n^k$ with respect to $\mathcal{R}_n^k$ for all $n, k \in \mathbb{N}$:
$\Gamma \vDash_{\mathcal{R}_n^k} \alpha \implies \Gamma \vdash_{L_n^k} \alpha$. -/
theorem completeness_Lnk_strong (n k : ℕ) {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : RNMatrixEntails (rnMatrixRnk Atom n k) Γ α) :
    HilbertDeriv (LnkAx n k) Γ α := by
  by_contra hnd
  rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian (LnkAx n k))
    (hilbertDeriv_isFinitary (LnkAx n k)) hnd with ⟨Δ, hΓΔ, hM⟩
  have hmb : (mbCciwAx : Set (Formula Atom)) ⊆ LnkAx n k := mbCciwAx_subset_LnkAx n k
  have hmbC : (mbCAx : Set (Formula Atom)) ⊆ LnkAx n k := mbCAx_subset_mbCciwAx.trans hmb
  have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ LnkAx n k := CPLPlusAx_subset_LnkAx n k
  have hres : canonicalSnapshot2 hmbC hM ∈ (rnMatrixRnk Atom n k).restricted := by
    cases k with
    | zero =>
      exact canonicalSnapshot2_mem_rnMatrixRn0 n hM
    | succ k =>
      refine ⟨canonicalSnapshot2_isNMatrixVal_M1 hmb (DnAx_subset_LnkAx (Nat.succ_le_succ
          (Nat.zero_le k))) hM,
        canonicalSnapshot2_satisfiesVCc (LnkAx_mono_k (Nat.zero_le _)) hM, ?_⟩
      intro j hj1 hjk β
      ext
      · apply Bool.eq_iff_iff.mpr
        rw [canonicalSnapshot2_val_iff hmbC hM, canonicalSnapshot2_val_iff hmbC hM]
        exact maximalNonTrivial_mem_iff_of_deriv_iff hCPL hM
          ((theorem_savior n hj1 (le_of_lt hjk) β).mono (Set.empty_subset _))
      · apply Bool.eq_iff_iff.mpr
        rw [canonicalSnapshot2_negVal_iff hmbC hM, canonicalSnapshot2_negVal_iff hmbC hM]
        exact (maximalNonTrivial_mem_iff_of_deriv_iff hCPL hM
          (.ax (IpAx_subset_LnkAx hj1 hjk ⟨β, rfl⟩))).symm
  have hD : ∀ γ ∈ Γ, canonicalSnapshot2 hmbC hM γ ∈ (rnMatrixRnk Atom n k).base.designated := by
    intro γ hγ
    have hD0 : canonicalSnapshot2 hmbC hM γ ∈ D0 :=
      (canonicalSnapshot2_mem_D0_iff hmbC hM γ).mpr (hΓΔ hγ)
    cases k <;> exact hD0
  have hα := h _ hres hD
  have hα0 : canonicalSnapshot2 hmbC hM α ∈ D0 := by
    cases k <;> exact hα
  exact hM.1 (.prem ((canonicalSnapshot2_mem_D0_iff hmbC hM α).mp hα0))

/-- Theorem `(Completeness of L_n^k)`: $\vDash_{\mathcal{R}_n^k} \alpha \implies
\vdash_{L_n^k} \alpha$. -/
theorem completeness_Lnk (n k : ℕ) {α : Formula Atom}
    (h : RNMatrixEntails (rnMatrixRnk Atom n k) (∅ : Set (Formula Atom)) α) :
    HilbertDeriv (LnkAx n k) (∅ : Set (Formula Atom)) α :=
  completeness_Lnk_strong n k h

/-- Combined strong soundness and completeness of $L_n^k$ with respect to $\mathcal{R}_n^k$. -/
theorem soundness_completeness_Lnk (n k : ℕ) (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv (LnkAx n k) Γ α ↔ RNMatrixEntails (rnMatrixRnk Atom n k) Γ α :=
  ⟨soundness_Lnk_strong n k, completeness_Lnk_strong n k⟩

/-! ### Fixed Point Theorem for the $L_n^k$ Hierarchy -/

/-- Lemma (Section *Pragmatics and Controlled Consistency*): let $n \ge 0$ and $m \ge n + 2$.
Then, for every $\alpha$ and $\beta$, $\neg\circ^m\alpha \vdash_{L_n^{n+1}} \beta$. -/
theorem neg_circIter_explodes {n m : ℕ} (hm : n + 2 ≤ m) (α β : Formula Atom) :
    HilbertDeriv (LnkAx n (n + 1)) ({.neg (Formula.circIter m α)} : Set (Formula Atom)) β := by
  have hm_eq : m = (n + 2) + (m - (n + 2)) := by omega
  have hm1_eq : m + 1 = (n + 2) + (m - (n + 2) + 1) := by omega
  have hcm : HilbertDeriv (LnkAx n (n + 1)) {.neg (Formula.circIter m α)}
      (Formula.circIter m α) := by
    rw [hm_eq, Formula.circIter_add]
    exact .ax (CcAx_subset_LnkAx n (n + 1) ⟨Formula.circIter (m - (n + 2)) α, rfl⟩)
  have hcm1 : HilbertDeriv (LnkAx n (n + 1)) {.neg (Formula.circIter m α)}
      (.circ (Formula.circIter m α)) := by
    rw [← Formula.circIter_succ, hm1_eq, Formula.circIter_add]
    exact .ax (CcAx_subset_LnkAx n (n + 1) ⟨Formula.circIter (m - (n + 2) + 1) α, rfl⟩)
  have hbc : HilbertDeriv (LnkAx n (n + 1)) {.neg (Formula.circIter m α)}
      (.imp (.circ (Formula.circIter m α))
        (.imp (Formula.circIter m α) (.imp (.neg (Formula.circIter m α)) β))) :=
    .ax ((mbCAx_subset_mbCciwAx.trans (mbCciwAx_subset_LnkAx n (n + 1)))
      (Or.inr ⟨Formula.circIter m α, β, rfl⟩))
  exact .mp (.mp (.mp hbc hcm1) hcm) (.prem (Set.mem_singleton _))

/-- Corollary `\label{coro:fixpoint}`: let $n \ge 0$ and $m \ge n + 2$. Then
$\vdash_{L_n^{n+1}} \neg\circ^m\neg\alpha \leftrightarrow \neg\circ^m\alpha$. -/
theorem coro_fixpoint {n m : ℕ} (hm : n + 2 ≤ m) (α : Formula Atom) :
    HilbertDeriv (LnkAx n (n + 1)) (∅ : Set (Formula Atom))
      (Formula.iff (.neg (Formula.circIter m (.neg α))) (.neg (Formula.circIter m α))) := by
  have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ LnkAx n (n + 1) :=
    CPLPlusAx_subset_LnkAx n (n + 1)
  apply hilbertDeriv_iff_intro hCPL
  · rw [← deduction_theorem hCPL]
    exact (neg_circIter_explodes hm (.neg α) (.neg (Formula.circIter m α))).mono (by simp)
  · rw [← deduction_theorem hCPL]
    exact (neg_circIter_explodes hm α (.neg (Formula.circIter m (.neg α)))).mono (by simp)

/-- Helper for the Fixed Point Theorem: axiom $(\mathrm{ip}^{n+1})$ is already derivable in
$L_n^{n+1}$. -/
theorem deriv_ip_succ_in_Lnk_succ (n : ℕ) (α : Formula Atom) :
    HilbertDeriv (LnkAx n (n + 1)) (∅ : Set (Formula Atom))
      (Formula.iff (.neg (Formula.circIter (n + 1) (.neg α)))
        (.neg (Formula.circIter (n + 1) α))) := by
  have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ LnkAx n (n + 1) :=
    CPLPlusAx_subset_LnkAx n (n + 1)
  have hmbC : (mbCAx : Set (Formula Atom)) ⊆ LnkAx n (n + 1) :=
    mbCAx_subset_mbCciwAx.trans (mbCciwAx_subset_LnkAx n (n + 1))
  have hsav : HilbertDeriv (LnkAx n (n + 1)) (∅ : Set (Formula Atom))
      (Formula.iff (Formula.circIter (n + 1) α) (Formula.circIter (n + 1) (.neg α))) :=
    theorem_savior n (Nat.succ_le_succ (Nat.zero_le n)) le_rfl α
  have hdir : ∀ (φ ψ : Formula Atom),
      HilbertDeriv (LnkAx n (n + 1)) (∅ : Set (Formula Atom))
        (.imp (Formula.circIter (n + 1) ψ) (Formula.circIter (n + 1) φ)) →
      HilbertDeriv (LnkAx n (n + 1)) (∅ : Set (Formula Atom))
        (.imp (.neg (Formula.circIter (n + 1) φ)) (.neg (Formula.circIter (n + 1) ψ))) := by
    intro φ ψ himp
    rw [← deduction_theorem hCPL]
    have htnd : HilbertDeriv (LnkAx n (n + 1)) {.neg (Formula.circIter (n + 1) φ)}
        (.or (Formula.circIter (n + 1) ψ) (.neg (Formula.circIter (n + 1) ψ))) :=
      .ax (hmbC (Or.inl (Or.inr ⟨Formula.circIter (n + 1) ψ, rfl⟩)))
    have hcase1 : HilbertDeriv (LnkAx n (n + 1)) {.neg (Formula.circIter (n + 1) φ)}
        (.imp (Formula.circIter (n + 1) ψ) (.neg (Formula.circIter (n + 1) ψ))) := by
      rw [← deduction_theorem hCPL]
      have hc1 : HilbertDeriv (LnkAx n (n + 1))
          (insert (Formula.circIter (n + 1) ψ) {.neg (Formula.circIter (n + 1) φ)})
          (Formula.circIter (n + 1) φ) :=
        .mp (himp.mono (Set.empty_subset _)) (.prem (Set.mem_insert _ _))
      have hcc : HilbertDeriv (LnkAx n (n + 1))
          (insert (Formula.circIter (n + 1) ψ) {.neg (Formula.circIter (n + 1) φ)})
          (.circ (Formula.circIter (n + 1) φ)) :=
        .ax (CcAx_subset_LnkAx n (n + 1) ⟨φ, rfl⟩)
      have hbc : HilbertDeriv (LnkAx n (n + 1))
          (insert (Formula.circIter (n + 1) ψ) {.neg (Formula.circIter (n + 1) φ)})
          (.imp (.circ (Formula.circIter (n + 1) φ))
            (.imp (Formula.circIter (n + 1) φ)
              (.imp (.neg (Formula.circIter (n + 1) φ)) (.neg (Formula.circIter (n + 1) ψ))))) :=
        .ax (hmbC (Or.inr ⟨Formula.circIter (n + 1) φ, .neg (Formula.circIter (n + 1) ψ), rfl⟩))
      exact .mp (.mp (.mp hbc hcc) hc1)
        (.prem (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact (hilbertDeriv_or_elim hCPL hcase1 (hilbertDeriv_imp_self hCPL _) htnd).mono (by simp)
  exact hilbertDeriv_iff_intro hCPL
    (hdir (.neg α) α (hilbertDeriv_iff_mp hCPL hsav))
    (hdir α (.neg α) (hilbertDeriv_iff_mpr hCPL hsav))

/-- Theorem `(Fixed Point Theorem)`: let $n \ge 0$ and $m \ge n + 2$. Then
$L_n^{n+1} = L_n^m$ (both logics have the exact same consequence relation). -/
theorem fixed_point_theorem {n m : ℕ} (hm : n + 2 ≤ m)
    (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv (LnkAx n (n + 1)) Γ α ↔ HilbertDeriv (LnkAx n m) Γ α := by
  apply hilbertDeriv_iff_of_mutually_derivable
  · intro φ hφ
    exact .ax (LnkAx_mono_k (by omega) hφ)
  · intro φ hφ
    cases m with
    | zero => omega
    | succ m' =>
      rcases hφ with (h1 | h2) | hip
      · exact .ax (Or.inl (Or.inl h1))
      · exact .ax (Or.inl (Or.inr h2))
      · rcases Set.mem_iUnion₂.mp hip with ⟨j, hj, ⟨β, rfl⟩⟩
        simp only [Set.mem_Ico] at hj
        by_cases hlt : j < n + 1
        · exact .ax (IpAx_subset_LnkAx hj.1 hlt ⟨β, rfl⟩)
        · by_cases heq : j = n + 1
          · subst heq
            exact deriv_ip_succ_in_Lnk_succ n β
          · exact coro_fixpoint (by omega) β

/-- Semantic Fixed Point corollary: for $n \ge 0$ and $m \ge n + 2$, the RNmatrices
$\mathcal{R}_n^{n+1}$ and $\mathcal{R}_n^m$ induce the exact same consequence relation. -/
theorem fixed_point_theorem_rnMatrix {n m : ℕ} (hm : n + 2 ≤ m)
    (Γ : Set (Formula Atom)) (α : Formula Atom) :
    RNMatrixEntails (rnMatrixRnk Atom n (n + 1)) Γ α ↔
      RNMatrixEntails (rnMatrixRnk Atom n m) Γ α := by
  rw [← soundness_completeness_Lnk n (n + 1), ← soundness_completeness_Lnk n m]
  exact fixed_point_theorem hm Γ α

end Papers.arxiv_2604_18766
