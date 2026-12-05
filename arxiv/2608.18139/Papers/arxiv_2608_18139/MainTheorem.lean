module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Papers.arxiv_2608_18139.SymmetricOperatorsGrn
public import Papers.arxiv_2608_18139.SymmetricSnDual

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Dual $G(r, n)$-Invariant Coordinates $U_k$, Main Theorem, and Bell Identity

Formalizes Section 5.2 (`\label{thm:main}`, `\label{lem:cancel}`, and the partial ordinary
Bell polynomial formula) together with the transfer expression $U_k(x) = u_k(x^r)$ from
Section 3.2 of `arXiv:2608.18139` under standard Lean axioms.

## Main declarations

- `grnDualCoord`, `grnDualCoord_def`, `grnDualCoord_eq_powSubst_dualSymmY`, `eval_grnDualCoord`:
  dual $G(r, n)$-invariant coordinate polynomials $U_k(x)$ and their transfer identity
  $U_k(x) = u_k(x^r)$.
- `grnDualCoord_isGrnInvariantPoly`, `isHomogeneous_grnDualCoord`, `map_grnDualCoord`,
  `grnDualCoord_one`, `grnDualCoord_triangular`: invariance, homogeneity of degree $r k$,
  base change along $\mathbb{Q} \to R$, $U_1(x) = \frac{1}{n} \sum_{i=1}^n x_i^r$, and
  triangularity over $\widetilde{E}_1, \dots, \widetilde{E}_{k-1}$.
- `thm_main_grnSymmDiffOp_via_transfer`, `thm_main_unique_via_transfer`: short existence and
  uniqueness proofs via `TransferOp.transfer_principle` and `fact_I_symmDiffOpY_dualSymmY`.
- `grnNormEsymmPart_linearIndependent`, `exists_grnNormEsymmPart_coords`,
  `mvPolynomial_eq_of_eval_distinctPowDomain`, `lem_cancel_grn_dual_sum`,
  `thm_main_grnSymmDiffOp_direct`, `thm_main_unique_triangular`, `thm_main_unique_rat`:
  self-contained direct existence, cancellation, and uniqueness proofs in $x$ via triangular
  elimination on `maxPart lam`.
- `dualSymmY_eq_ordBellPoly`, `grnDualCoord_eq_ordBellPoly`: expression of $u_k$ and $U_k$ in
  terms of partial ordinary Bell polynomials `ordBellPoly`.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`):
  - Section 3.2 (`\label{rem:transfertusage}`): `grnDualCoord_eq_powSubst_dualSymmY`,
    `eval_grnDualCoord`.
  - Section 5.2 (`\label{thm:main}`): `grnDualCoord`, `thm_main_grnSymmDiffOp_via_transfer`,
    `thm_main_unique_via_transfer`, `thm_main_grnSymmDiffOp_direct`,
    `thm_main_unique_triangular`, `thm_main_unique_rat`.
  - Section 5.2 (`\label{lem:cancel}`): `lem_cancel_grn_dual_sum`.
  - Section 5.2 ($\hat B_{k,t}$ Bell polynomial remark): `dualSymmY_eq_ordBellPoly`,
    `grnDualCoord_eq_ordBellPoly`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section DualCoordinatesGrn

/-- The $k$-th dual $G(r, n)$-invariant coordinate polynomial
$U_k(x) := \sum_{\lambda \vdash k} (-1)^{l(\lambda)-1}
\frac{(l(\lambda)-1)!}{\prod_{h=1}^k m_h(\lambda)!} \widetilde{E}_\lambda(x)$. -/
noncomputable def grnDualCoord (n k r : ℕ) (R : Type*) [Field R] : MvPolynomial (Fin n) R :=
  ∑ lam : k.Partition, dualCoeff k R lam • grnNormEsymmPart n R r lam

theorem grnDualCoord_def (n k r : ℕ) (R : Type*) [Field R] :
    grnDualCoord n k r R = ∑ lam : k.Partition, dualCoeff k R lam • grnNormEsymmPart n R r lam :=
  rfl

/-- Polynomial transfer identity $U_k(x) = u_k(x^r)$ via `powSubst r n R`. -/
theorem grnDualCoord_eq_powSubst_dualSymmY (n k r : ℕ) (R : Type*) [Field R] :
    grnDualCoord n k r R = powSubst r n R (dualSymmY n k R) := by
  rw [grnDualCoord_def, dualSymmY_def, map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, grnNormEsymmPart_def]

/-- Pointwise evaluation identity $U_k(x) = u_k(x^r)$ for all $x \in \mathbb{C}^n$. -/
@[simp] theorem eval_grnDualCoord (n k r : ℕ) (x : Fin n → ℂ) :
    MvPolynomial.eval x (grnDualCoord n k r ℂ) =
      MvPolynomial.eval (powVec r x) (dualSymmY n k ℂ) := by
  rw [grnDualCoord_eq_powSubst_dualSymmY, eval_powSubst]

/-- The polynomial $U_k$ is $G(r, n)$-invariant over $\mathbb{C}$. -/
theorem grnDualCoord_isGrnInvariantPoly (n k r : ℕ) :
    IsGrnInvariantPoly n r (grnDualCoord n k r ℂ) := by
  rw [grnDualCoord_eq_powSubst_dualSymmY]
  exact powSubst_isGrnInvariantPoly (dualSymmY_isSymmetric n k ℂ)

/-- The polynomial $U_k$ is homogeneous of degree $r k$. -/
theorem isHomogeneous_grnDualCoord (n k r : ℕ) (R : Type*) [Field R] :
    (grnDualCoord n k r R).IsHomogeneous (r * k) := by
  rw [grnDualCoord_eq_powSubst_dualSymmY]
  exact isHomogeneous_powSubst r n R (isHomogeneous_dualSymmY n k R)

/-- Base change of $U_k$ along `algebraMap ℚ R` for any characteristic-zero field $R$. -/
theorem map_grnDualCoord (n k r : ℕ) (R : Type*) [Field R] [CharZero R] :
    MvPolynomial.map (algebraMap ℚ R) (grnDualCoord n k r ℚ) = grnDualCoord n k r R := by
  rw [grnDualCoord_eq_powSubst_dualSymmY, grnDualCoord_eq_powSubst_dualSymmY, map_powSubst,
    map_dualSymmY]

/-- Explicit formula $U_1(x) = \frac{1}{n} \sum_{i=1}^n x_i^r$ for $1 \le n$. -/
theorem grnDualCoord_one {n : ℕ} (r : ℕ) (R : Type*) [Field R] [CharZero R] (hn : 1 ≤ n) :
    grnDualCoord n 1 r R = ((n : R)⁻¹) • ∑ i : Fin n, MvPolynomial.X i ^ r := by
  rw [grnDualCoord_eq_powSubst_dualSymmY, dualSymmY_one R hn, map_smul, map_sum]
  simp_rw [powSubst_X]

/-- Triangularity: for $1 \le k$, $U_k - \widetilde{E}_k$ belongs to the $R$-subalgebra
generated by $\widetilde{E}_1, \dots, \widetilde{E}_{k-1}$. -/
theorem grnDualCoord_triangular (n k r : ℕ) (R : Type*) [Field R] (hk : 1 ≤ k) :
    grnDualCoord n k r R - grnNormEsymm n R r k ∈
      Algebra.adjoin R (Set.range fun j : Fin (k - 1) ↦ grnNormEsymm n R r (j.1 + 1)) := by
  rw [grnDualCoord_eq_powSubst_dualSymmY, grnNormEsymm_def, ← map_sub]
  refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun c ↦ ?_) (fun _ _ _ _ ha hb ↦ ?_)
    (fun _ _ _ _ ha hb ↦ ?_) (dualSymmY_triangular n k R hk)
  · rcases hy with ⟨j, rfl⟩
    exact Algebra.subset_adjoin ⟨j, (grnNormEsymm_def n R r (j.1 + 1)).symm⟩
  · rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  · rw [map_add]; exact Subalgebra.add_mem _ ha hb
  · rw [map_mul]; exact Subalgebra.mul_mem _ ha hb

/-- Two polynomials in $\mathbb{C}[x]$ that agree everywhere on the unramified domain $\Omega'$
($r \ge 1$) are equal as polynomials. -/
theorem mvPolynomial_eq_of_eval_distinctPowDomain {n r : ℕ} (hr : 1 ≤ r)
    {p q : MvPolynomial (Fin n) ℂ}
    (h : ∀ x ∈ distinctPowDomain n r, MvPolynomial.eval x p = MvPolynomial.eval x q) :
    p = q := by
  classical
  let F := Finset.univ.filter (fun t : Fin n × Fin n ↦ t.1 < t.2)
  let disc : MvPolynomial (Fin n) ℂ :=
    (∏ i : Fin n, MvPolynomial.X i) * ∏ t ∈ F, (MvPolynomial.X t.1 ^ r - MvPolynomial.X t.2 ^ r)
  have hdisc_ne : disc ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval fun i : Fin n ↦ ((i.1 + 1 : ℕ) : ℂ)) h0
    simp only [disc, map_mul, map_prod, map_sub, map_pow, MvPolynomial.eval_X, map_zero,
      mul_eq_zero, Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨i, _, hi0⟩ | ⟨⟨i, j⟩, hij, hd⟩
    · exact Nat.succ_ne_zero i.1 (by exact_mod_cast hi0)
    · have hlt : (i.1 + 1) ^ r < (j.1 + 1) ^ r :=
        Nat.pow_lt_pow_left (Nat.succ_lt_succ (Finset.mem_filter.mp hij).2) (by omega)
      have hne : (((i.1 + 1 : ℕ) : ℂ) ^ r) ≠ (((j.1 + 1 : ℕ) : ℂ) ^ r) := by
        exact_mod_cast hlt.ne
      exact hne (sub_eq_zero.mp hd)
  by_contra hpq
  have hex : ∃ x : Fin n → ℂ, MvPolynomial.eval x ((p - q) * disc) ≠ 0 := by
    by_contra hall; push Not at hall
    exact mul_ne_zero (sub_ne_zero.mpr hpq) hdisc_ne
      (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  rcases hex with ⟨x, hx⟩
  rw [map_mul, map_sub] at hx
  refine left_ne_zero_of_mul hx (sub_eq_zero.mpr (h x ⟨fun i hxi0 ↦ ?_, fun i j hij hpow ↦ ?_⟩))
  · apply right_ne_zero_of_mul hx
    simp only [disc, map_mul, map_prod, MvPolynomial.eval_X]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) hxi0) _
  · apply right_ne_zero_of_mul hx
    simp only [disc, map_mul, map_prod, map_sub, map_pow, MvPolynomial.eval_X]
    refine mul_eq_zero_of_right _ ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩)
        (by simp [hpow])
    · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hgt⟩)
        (by simp [hpow])

end DualCoordinatesGrn

section TransferProof

/-- Short existence proof via transfer: for $1 \le k \le n$, $1 \le d$, $1 \le r$, and
$x \in \Omega'$, $\mathcal{D}_d U_k(x) = \delta_{d, k}$, proved via
`TransferOp.transfer_principle` and `fact_I_symmDiffOpY_dualSymmY`. -/
theorem thm_main_grnSymmDiffOp_via_transfer {n k d r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d)
    (hr : 1 ≤ r) {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
      if d = k then 1 else 0 := by
  let η : (Fin n → ℂ) → ℂ := fun y ↦ MvPolynomial.eval y (dualSymmY n k ℂ)
  have hη : DifferentiableOn ℂ η (distinctSnDomain n) := fun y _ ↦
    (MvPolynomial.hasFDerivAt_eval _ y).differentiableAt.differentiableWithinAt
  let hy := powVec_mem_distinctSnDomain_of_mem_distinctPowDomain hx
  have htr := TransferOp.transfer_principle hr (symmDiffTransferOp d (n := n))
    (isOpen_distinctSnDomain n) hη hx.1
    (fun σ hσ ↦ by rw [symmDiffTransferOp_swapSubgroup d, Subgroup.mem_bot] at hσ; exact hσ ▸ hy)
    (fun q hq σ hσ ↦ by
      rw [symmDiffTransferOp_swapSubgroup d, Subgroup.mem_bot] at hσ
      exact hσ ▸ symmDiffTransferOp_denoms_ne_zero_of_mem_distinctPowDomain d hx q hq)
  rw [symmDiffTransferOp_evalX, symmDiffTransferOp_evalY] at htr
  rw [show (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) = fun z ↦ η (powVec r z) from
    funext fun z ↦ eval_grnDualCoord n k r z, htr]
  exact fact_I_symmDiffOpY_dualSymmY hk hkn hd (injective_of_mem_distinctSnDomain hy)

/-- Short uniqueness proof via transfer: any $G(r, n)$-invariant polynomial $p \in \mathbb{C}[x]$
homogeneous of degree $r k$ ($1 \le k \le n$, $1 \le r$) satisfying
$\mathcal{D}_d p = \delta_{d, k}$ on $\Omega'$ for $1 \le d \le n$ equals
`grnDualCoord n k r ℂ`. -/
theorem thm_main_unique_via_transfer {n k r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hr : 1 ≤ r)
    {p : MvPolynomial (Fin n) ℂ} (hp_inv : IsGrnInvariantPoly n r p)
    (hp_hom : p.IsHomogeneous (r * k))
    (hp_diff : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ x ∈ distinctPowDomain n r,
      grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z p) x = if d = k then 1 else 0) :
    p = grnDualCoord n k r ℂ := by
  obtain ⟨ψ, hψ_symm, hψp⟩ :=
    (mem_grnInvariantSubalgebra_iff_exists_symmetric hr).mp
      (mem_grnInvariantSubalgebra_iff.mpr hp_inv)
  have hψ_hom : ψ.IsHomogeneous k :=
    (isHomogeneous_powSubst_iff hr ℂ).mp (hψp ▸ hp_hom)
  have hψ_diff_sn : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ y ∈ distinctSnDomain n,
      symmDiffOpY d (fun z ↦ MvPolynomial.eval z ψ) y = if d = k then 1 else 0 := by
    intro d hd hdn y hy
    obtain ⟨x, hxy⟩ := powVec_surjective hr y
    have hx : x ∈ distinctPowDomain n r := by
      refine ⟨fun i hxi0 ↦ hy.1 i ?_, fun i j hij hpow ↦ hy.2 i j hij ?_⟩
      · simpa [← congrFun hxy i, powVec_apply, zero_pow (by omega : r ≠ 0)] using
          congrArg (· ^ r) hxi0
      · simpa [← congrFun hxy i, ← congrFun hxy j, powVec_apply] using hpow
    let η : (Fin n → ℂ) → ℂ := fun z ↦ MvPolynomial.eval z ψ
    have hη : DifferentiableOn ℂ η (distinctSnDomain n) := fun z _ ↦
      (MvPolynomial.hasFDerivAt_eval _ z).differentiableAt.differentiableWithinAt
    have htr := TransferOp.transfer_principle hr (symmDiffTransferOp d (n := n))
      (isOpen_distinctSnDomain n) hη hx.1
      (fun σ hσ ↦ by
        rw [symmDiffTransferOp_swapSubgroup d, Subgroup.mem_bot] at hσ
        exact hσ ▸ hxy.symm ▸ hy)
      (fun q hq σ hσ ↦ by
        rw [symmDiffTransferOp_swapSubgroup d, Subgroup.mem_bot] at hσ
        exact hσ ▸ symmDiffTransferOp_denoms_ne_zero_of_mem_distinctPowDomain d hx q hq)
    rw [symmDiffTransferOp_evalX, symmDiffTransferOp_evalY] at htr
    have hp_ev : (fun z ↦ MvPolynomial.eval z p) = fun z ↦ η (powVec r z) := funext fun z ↦ by
      rw [← hψp, eval_powSubst]
    rw [← hxy, ← htr, ← hp_ev]
    exact hp_diff d hd hdn x hx
  have hψ_diff : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ y : Fin n → ℂ, Function.Injective y →
      symmDiffOpY d (fun z ↦ MvPolynomial.eval z ψ) y = if d = k then 1 else 0 := by
    intro d hd hdn y hy
    let a : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ)⁻¹
    have ha_tend : Filter.Tendsto a Filter.atTop (nhds 0) := by
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0))
      refine hcomp.congr fun m ↦ ?_
      simp only [Function.comp_apply, one_div, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, a]; push_cast; rfl
    let yt : ℂ → (Fin n → ℂ) := fun t i ↦ y i + t
    have hyt_cont : Continuous yt := continuous_pi fun i ↦ continuous_const.add continuous_id
    have hev_nz : ∀ᶠ m in Filter.atTop, ∀ i : Fin n, yt (a m) i ≠ 0 := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      by_cases hyi : y i = 0
      · exact Filter.Eventually.of_forall fun m ↦ by
          simpa [yt, hyi, a] using inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero m :
            ((m + 1 : ℕ) : ℂ) ≠ 0)
      · exact (by simpa using tendsto_const_nhds.add ha_tend :
          Filter.Tendsto (fun m ↦ y i + a m) Filter.atTop (nhds (y i))).eventually_ne hyi
    have hev_val : ∀ᶠ m in Filter.atTop,
        symmDiffOpY d (fun z ↦ MvPolynomial.eval z ψ) (yt (a m)) = if d = k then 1 else 0 :=
      hev_nz.mono fun m hm ↦ hψ_diff_sn d hd hdn (yt (a m))
        ⟨hm, fun i j hij h ↦ hij (hy (add_right_cancel h))⟩
    have hsum_cont : ∀ {ι : Type} (s : Finset ι) (g : ι → ℂ → ℂ),
        (∀ b ∈ s, Continuous (g b)) → Continuous (fun t ↦ ∑ b ∈ s, g b t) := fun s g hg ↦ by
      classical
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert b s hb ih =>
        simp_rw [Finset.sum_insert hb]
        exact (hg b (Finset.mem_insert_self b s)).add
          (ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc))
    have hcont_op : Continuous (fun t : ℂ ↦
        symmDiffOpY d (fun z ↦ MvPolynomial.eval z ψ) (yt t)) := by
      simp only [symmDiffOpY_def, diffOpY_def]
      refine continuous_const.mul (hsum_cont _ _ fun I _ ↦ hsum_cont _ _ fun i _ ↦ ?_)
      have hpd : Continuous (fun t : ℂ ↦
          partialDeriv i (fun z ↦ MvPolynomial.eval z ψ) (yt t)) := by
        simp_rw [partialDeriv_eval]
        exact (MvPolynomial.continuous_eval (p := MvPolynomial.pderiv i ψ)).comp hyt_cont
      simp_rw [show ∀ t : ℂ, ∏ j ∈ I.erase i, (yt t j - yt t i) =
          ∏ j ∈ I.erase i, (y j - y i) from fun t ↦
        Finset.prod_congr rfl fun j _ ↦ by dsimp [yt]; ring]
      exact hpd.div_const _
    have hlim_op : Filter.Tendsto (fun m ↦
        symmDiffOpY d (fun z ↦ MvPolynomial.eval z ψ) (yt (a m))) Filter.atTop
        (nhds (symmDiffOpY d (fun z ↦ MvPolynomial.eval z ψ) y)) := by
      have h0 : yt 0 = y := funext fun i ↦ add_zero (y i)
      rw [← h0]; exact (hcont_op.tendsto 0).comp ha_tend
    exact tendsto_nhds_unique hlim_op
      (tendsto_const_nhds.congr' (hev_val.mono fun _ h ↦ h.symm))
  have hψ_eq := fact_I_dualSymmY_unique_complex hk hkn hψ_symm hψ_hom hψ_diff
  rw [← hψp, hψ_eq, grnDualCoord_eq_powSubst_dualSymmY]

end TransferProof

section DirectTriangularProof

private noncomputable def grnNormScale (n : ℕ) {k : ℕ} (lam : k.Partition) : ℂ :=
  (lam.parts.map fun h ↦ (((n - h).factorial : ℂ) / (n.factorial : ℂ))).prod

private lemma grnNormScale_ne_zero (n : ℕ) {k : ℕ} (lam : k.Partition) :
    grnNormScale n lam ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ by
  rcases Multiset.mem_map.mp h0 with ⟨h, _, hdiv⟩
  exact absurd hdiv (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

private lemma normEsymmPart_eq_scale_esymmPart {n k : ℕ} (hkn : k ≤ n) (lam : k.Partition) :
    normEsymmPart n ℂ lam = grnNormScale n lam • MvPolynomial.esymmPart (Fin n) ℂ lam := by
  have hgen : ∀ m : Multiset ℕ, (∀ h ∈ m, h ≤ n) → (m.map (normEsymm n ℂ)).prod =
      (m.map fun h ↦ (((n - h).factorial : ℂ) / (n.factorial : ℂ))).prod •
        (m.map (MvPolynomial.esymm (Fin n) ℂ)).prod := fun m ↦
    Multiset.induction_on m (fun _ ↦ by simp) fun a m ih hm ↦ by
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons,
        normEsymm_of_le n ℂ (hm a (Multiset.mem_cons_self a m)),
        ih fun h hh ↦ hm h (Multiset.mem_cons_of_mem hh)]
      simp only [MvPolynomial.smul_eq_C_mul, map_mul]; ring
  rw [normEsymmPart_def, grnNormScale, MvPolynomial.esymmPart]
  exact hgen lam.parts fun h hh ↦ (lam.le_of_mem_parts hh).trans hkn

private def partitionEquivLE {n k : ℕ} (hkn : k ≤ n) : k.Partition ≃ PartitionLE n k :=
  ⟨fun lam ↦ ⟨lam, fun _ hp ↦ (lam.le_of_mem_parts hp).trans hkn⟩, Subtype.val, fun _ ↦ rfl,
    fun _ ↦ rfl⟩

private lemma sum_partitionLE_eq {n k : ℕ} (hkn : k ≤ n) (d : k.Partition → ℂ) :
    ∑ mu : PartitionLE n k,
        (d mu.1 * grnNormScale n mu.1) • MvPolynomial.esymmPart (Fin n) ℂ mu.1 =
      ∑ lam : k.Partition, d lam • normEsymmPart n ℂ lam := by
  rw [← (partitionEquivLE hkn).sum_comp]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
  change (d lam * grnNormScale n lam) • MvPolynomial.esymmPart (Fin n) ℂ lam = _
  rw [normEsymmPart_eq_scale_esymmPart hkn lam, smul_smul]

/-- For $k \le n$ and $r \ge 1$, the family $\{\widetilde{E}_\lambda\}_{\lambda \vdash k}$ is
$\mathbb{C}$-linearly independent in $\mathbb{C}[x]$. -/
theorem grnNormEsymmPart_linearIndependent {n k r : ℕ} (hkn : k ≤ n) (hr : 1 ≤ r) :
    LinearIndependent ℂ (fun lam : k.Partition ↦ grnNormEsymmPart n ℂ r lam) := by
  rw [Fintype.linearIndependent_iff]; intro c hc lam
  have hc_y : ∑ mu : k.Partition, c mu • normEsymmPart n ℂ mu = 0 := by
    apply powSubst_injective hr ℂ
    rw [map_sum, map_zero, ← hc]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [map_smul, grnNormEsymmPart_def]
  have hsub : ∑ mu : PartitionLE n k,
      (c mu.1 * grnNormScale n mu.1) • esymmPart_basis n k ℂ mu = 0 := by
    apply Subtype.ext; apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, esymmPart_basis_apply,
      ZeroMemClass.coe_zero]
    rw [sum_partitionLE_eq hkn c, hc_y]
  exact eq_zero_of_ne_zero_of_mul_right_eq_zero (grnNormScale_ne_zero n lam)
    (Fintype.linearIndependent_iff.mp (esymmPart_basis n k ℂ).linearIndependent _ hsub
      (partitionEquivLE hkn lam))

/-- For $k \le n$ and $r \ge 1$, every $G(r, n)$-invariant homogeneous polynomial
$q \in \mathbb{C}[x]$ of degree $r k$ expands in $\{\widetilde{E}_\lambda\}_{\lambda \vdash k}$.
-/
theorem exists_grnNormEsymmPart_coords {n k r : ℕ} (hkn : k ≤ n) (hr : 1 ≤ r)
    {q : MvPolynomial (Fin n) ℂ} (hq_inv : IsGrnInvariantPoly n r q)
    (hq_hom : q.IsHomogeneous (r * k)) :
    ∃ c : k.Partition → ℂ, q = ∑ lam : k.Partition, c lam • grnNormEsymmPart n ℂ r lam := by
  obtain ⟨q₀, hq₀_symm, hq₀_eq⟩ :=
    (mem_grnInvariantSubalgebra_iff_exists_symmetric hr).mp
      (mem_grnInvariantSubalgebra_iff.mpr hq_inv)
  have hq₀_hom : q₀.IsHomogeneous k :=
    (isHomogeneous_powSubst_iff hr ℂ).mp (hq₀_eq ▸ hq_hom)
  let q_elem : esymmPartHomogeneousSubmodule n k ℂ :=
    ⟨⟨q₀, hq₀_symm⟩, (mem_esymmPartHomogeneousSubmodule_iff _).mpr hq₀_hom⟩
  let c₀ := (esymmPart_basis n k ℂ).repr q_elem
  refine ⟨fun lam ↦ c₀ (partitionEquivLE hkn lam) / grnNormScale n lam, ?_⟩
  have hv := congrArg (fun x : esymmPartHomogeneousSubmodule n k ℂ ↦ x.1.1)
    ((esymmPart_basis n k ℂ).sum_repr q_elem)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, esymmPart_basis_apply] at hv
  change ∑ mu : PartitionLE n k, c₀ mu • MvPolynomial.esymmPart (Fin n) ℂ mu.1 = q₀ at hv
  have hq₀_exp : q₀ = ∑ lam : k.Partition,
      (c₀ (partitionEquivLE hkn lam) / grnNormScale n lam) • normEsymmPart n ℂ lam := by
    rw [← hv, ← sum_partitionLE_eq hkn]; refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [show partitionEquivLE hkn mu.1 = mu from Subtype.ext rfl,
      div_mul_cancel₀ _ (grnNormScale_ne_zero n mu.1)]
  rw [← hq₀_eq, hq₀_exp, map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, grnNormEsymmPart_def]

/-- Combinatorial cancellation identity: for $1 \le d < k$ and $\rho \vdash (k - d)$,
the sum of $m_h(\lambda) (-1)^{l(\lambda)-1} \frac{(l(\lambda)-1)!}{\prod_g m_g(\lambda)!}$
over all $d \le h \le k$ and $\lambda \vdash k$ with $h \in \lambda$ and
$\lambda - d\varepsilon_h = \rho$ vanishes. -/
theorem lem_cancel_grn_dual_sum {k d : ℕ} (R : Type*) [Field R] [CharZero R]
    (hd : 1 ≤ d) (hdk : d < k) (ρ : (k - d).Partition) :
    ∑ h ∈ Finset.Icc d k, ∑ lam : k.Partition,
      (if h ∈ lam.parts ∧ partitionReplace₀ lam h d = ρ then
        (lam.parts.count h : R) * dualCoeff k R lam else 0) = 0 :=
  sn_dual_cancel_sum R hd hdk ρ

private lemma dualCoeff_indiscrete_grn {k : ℕ} (R : Type*) [Field R] (hk : 1 ≤ k) :
    dualCoeff k R (Nat.Partition.indiscrete k) = 1 := by
  classical
  have hp : ∏ h ∈ Finset.Icc 1 k, (({k} : Multiset ℕ).count h).factorial = 1 :=
    Finset.prod_eq_one fun h _ ↦ by by_cases heq : h = k <;> simp [heq]
  rw [dualCoeff_def, Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton]
  norm_cast; simp [hp]

private lemma eq_indiscrete_of_mem_grn {k : ℕ} (lam : k.Partition) (hk : k ∈ lam.parts) :
    lam = Nat.Partition.indiscrete k := by
  have hsum := congr_arg Multiset.sum (Multiset.cons_erase hk)
  rw [Multiset.sum_cons, lam.parts_sum] at hsum
  have her0 : lam.parts.erase k = 0 := Multiset.eq_zero_of_forall_notMem fun q hq ↦ by
    have := Multiset.le_sum_of_mem hq; have := lam.parts_pos (Multiset.mem_of_mem_erase hq); omega
  ext q; rw [← Multiset.cons_erase hk, her0,
    Nat.Partition.indiscrete_parts (Nat.pos_iff_ne_zero.mp (lam.parts_pos hk))]; simp

private lemma partitionReplace_parts_grn {k h d : ℕ} (lam : k.Partition) (hd : d ≤ h)
    (hh : h ∈ lam.parts) :
    (partitionReplace lam hd hh).parts =
      if h = d then lam.parts.erase h else (h - d) ::ₘ lam.parts.erase h := rfl

/-- Direct existence in $x$: for $1 \le k \le n$, $1 \le d$, $1 \le r$, and $x \in \Omega'$,
$\mathcal{D}_d U_k(x) = \delta_{d, k}$, proved directly from
`cor_cor7_grnSymmDiffOp_grnNormEsymm`, `cor_cor8_grnSymmDiffOp_grnNormEsymmPart`, linearity
of `grnSymmDiffOp`, and `lem_cancel_grn_dual_sum` without invoking `fact_I_symmDiffOpY_dualSymmY`.
-/
theorem thm_main_grnSymmDiffOp_direct {n k d r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d)
    (hr : 1 ≤ r) {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
      if d = k then 1 else 0 := by
  classical
  have hlin : grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
      ∑ lam : k.Partition, dualCoeff k ℂ lam *
        grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (grnNormEsymmPart n ℂ r lam)) x := by
    rw [grnDualCoord_def]
    simp_rw [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    rw [grnSymmDiffOp_sum d r Finset.univ
      (fun lam z ↦ dualCoeff k ℂ lam * MvPolynomial.eval z (grnNormEsymmPart n ℂ r lam))
      fun lam _ ↦
        (differentiableAt_const _).mul (MvPolynomial.hasFDerivAt_eval _ x).differentiableAt]
    exact Finset.sum_congr rfl fun lam _ ↦ grnSymmDiffOp_smul d r _ _ x
  rw [hlin]
  rcases lt_trichotomy d k with hdk | rfl | hkd
  · simp only [Nat.ne_of_lt hdk, ↓reduceIte]
    simp_rw [fun lam : k.Partition ↦ cor_cor8_grnSymmDiffOp_grnNormEsymmPart hr hd lam
      (fun _ hp ↦ (lam.le_of_mem_parts hp).trans hkn) hx]
    have hsplit : (∑ lam : k.Partition, dualCoeff k ℂ lam *
          ∑ h ∈ Finset.Icc d k, (lam.parts.count h : ℂ) *
            MvPolynomial.eval x (grnNormEsymmPart n ℂ r (partitionReplace₀ lam h d))) =
        ∑ ρ : (k - d).Partition,
          (∑ h ∈ Finset.Icc d k, ∑ lam : k.Partition,
            if h ∈ lam.parts ∧ partitionReplace₀ lam h d = ρ then
              (lam.parts.count h : ℂ) * dualCoeff k ℂ lam else 0) *
            MvPolynomial.eval x (grnNormEsymmPart n ℂ r ρ) := by
      symm; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (k - d).Partition))]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hmem : h ∈ lam.parts
      · simp only [hmem, true_and, ite_mul, zero_mul, eq_comm, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]; ring
      · simp [hmem]
    rw [hsplit]
    exact Finset.sum_eq_zero fun ρ _ ↦ by rw [lem_cancel_grn_dual_sum ℂ hd hdk ρ, zero_mul]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single (Nat.Partition.indiscrete d)]
    · have hind : grnNormEsymmPart n ℂ r (Nat.Partition.indiscrete d) = grnNormEsymm n ℂ r d := by
        rw [grnNormEsymmPart_def, normEsymmPart_indiscrete n ℂ hk, grnNormEsymm_def]
      rw [dualCoeff_indiscrete_grn ℂ hk, one_mul, hind,
        cor_cor7_grnSymmDiffOp_grnNormEsymm hr hd hkn hx]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, grnNormEsymm_def, normEsymm_zero, map_one]
    · intro lam _ hne
      rw [cor_cor8_grnSymmDiffOp_grnNormEsymmPart hr hd lam
        (fun _ hp ↦ (lam.le_of_mem_parts hp).trans hkn) hx, Finset.Icc_self, Finset.sum_singleton]
      simp [Multiset.count_eq_zero.mpr fun hm ↦ hne (eq_indiscrete_of_mem_grn lam hm)]
    · intro hmiss; exact absurd (Finset.mem_univ (Nat.Partition.indiscrete d)) hmiss
  · simp only [Nat.ne_of_gt hkd, ↓reduceIte]
    refine Finset.sum_eq_zero fun lam _ ↦ ?_
    rw [cor_cor8_grnSymmDiffOp_grnNormEsymmPart hr hd lam
      (fun _ hp ↦ (lam.le_of_mem_parts hp).trans hkn) hx,
      Finset.Icc_eq_empty (not_le.mpr hkd), Finset.sum_empty, mul_zero]

private def maxPart {k : ℕ} (lam : k.Partition) : ℕ := lam.parts.toFinset.sup id

private lemma le_maxPart {k : ℕ} {lam : k.Partition} {p : ℕ} (hp : p ∈ lam.parts) :
    p ≤ maxPart lam := Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hp)

private lemma maxPart_mem {k : ℕ} (hk : 1 ≤ k) (lam : k.Partition) : maxPart lam ∈ lam.parts := by
  have hne : lam.parts.toFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have hs := lam.parts_sum; rw [Multiset.toFinset_eq_empty.mp hemp, Multiset.sum_zero] at hs
    omega
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup lam.parts.toFinset hne id
  rw [maxPart, hsup]; exact Multiset.mem_toFinset.mp hm

/-- Direct uniqueness in $x$ over $\mathbb{C}$ by triangular elimination on `maxPart lam`: any
$G(r, n)$-invariant polynomial $p \in \mathbb{C}[x]$ homogeneous of degree $r k$ ($1 \le k \le n$,
$1 \le r$) satisfying $\mathcal{D}_d p = \delta_{d, k}$ on $\Omega'$ for $1 \le d \le n$ equals
`grnDualCoord n k r ℂ`, proved without invoking `fact_I_dualSymmY_unique_complex`. -/
theorem thm_main_unique_triangular {n k r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hr : 1 ≤ r)
    {p : MvPolynomial (Fin n) ℂ} (hp_inv : IsGrnInvariantPoly n r p)
    (hp_hom : p.IsHomogeneous (r * k))
    (hp_diff : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ x ∈ distinctPowDomain n r,
      grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z p) x = if d = k then 1 else 0) :
    p = grnDualCoord n k r ℂ := by
  classical
  let q : MvPolynomial (Fin n) ℂ := p - grnDualCoord n k r ℂ
  have hq_inv : IsGrnInvariantPoly n r q := (grnInvariantSubalgebra n r).sub_mem hp_inv
    (grnDualCoord_isGrnInvariantPoly n k r)
  have hq_hom : q.IsHomogeneous (r * k) := hp_hom.sub (isHomogeneous_grnDualCoord n k r ℂ)
  have hq_diff : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ x ∈ distinctPowDomain n r,
      grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z q) x = 0 := fun d hd hdn x hx ↦ by
    have hsub : (fun z ↦ MvPolynomial.eval z q) = fun z ↦
        MvPolynomial.eval z p + (-1 : ℂ) * MvPolynomial.eval z (grnDualCoord n k r ℂ) :=
      funext fun z ↦ by simp only [q, map_sub]; ring
    rw [hsub, grnSymmDiffOp_add d r (φ := fun z ↦ MvPolynomial.eval z p)
        (η := fun z ↦ (-1 : ℂ) * MvPolynomial.eval z (grnDualCoord n k r ℂ))
        (MvPolynomial.hasFDerivAt_eval _ x).differentiableAt
        ((differentiableAt_const _).mul (MvPolynomial.hasFDerivAt_eval _ x).differentiableAt),
      grnSymmDiffOp_smul, hp_diff d hd hdn x hx,
      thm_main_grnSymmDiffOp_direct hk hkn hd hr hx]
    ring
  obtain ⟨c, hq_expand⟩ := exists_grnNormEsymmPart_coords hkn hr hq_inv hq_hom
  have hc_step : ∀ d : ℕ, 1 ≤ d → d ≤ k →
      (∀ lam : k.Partition, d < maxPart lam → c lam = 0) →
      ∀ lam : k.Partition, maxPart lam = d → c lam = 0 := by
    intro d hd hdk hgt lam hlam
    have hpoly : ∑ mu : k.Partition with maxPart mu = d,
        (c mu * (mu.parts.count d : ℂ)) •
          grnNormEsymmPart n ℂ r (partitionReplace₀ mu d d) = 0 := by
      refine mvPolynomial_eq_of_eval_distinctPowDomain hr fun x hx ↦ ?_
      rw [map_zero, map_sum]
      have hzero := hq_diff d hd (hdk.trans hkn) x hx
      have hsum_op : grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z q) x =
          ∑ mu : k.Partition, grnSymmDiffOp d r
            (fun z ↦ MvPolynomial.eval z (c mu • grnNormEsymmPart n ℂ r mu)) x := by
        rw [hq_expand]; simp_rw [map_sum]
        exact grnSymmDiffOp_sum d r Finset.univ _ fun mu _ ↦
          (MvPolynomial.hasFDerivAt_eval _ x).differentiableAt
      rw [hsum_op] at hzero
      have hza : ∀ mu : k.Partition, ∀ h : ℕ, maxPart mu < h → (mu.parts.count h : ℂ) *
          MvPolynomial.eval x (grnNormEsymmPart n ℂ r (partitionReplace₀ mu h d)) = 0 :=
        fun mu h _ ↦ by
          have hnot : h ∉ mu.parts := fun hm ↦ by have := le_maxPart hm; omega
          simp [Multiset.count_eq_zero.mpr hnot]
      have hterm : ∀ mu : k.Partition,
          grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (c mu • grnNormEsymmPart n ℂ r mu)) x =
            if maxPart mu = d then MvPolynomial.eval x ((c mu * (mu.parts.count d : ℂ)) •
              grnNormEsymmPart n ℂ r (partitionReplace₀ mu d d)) else 0 := fun mu ↦ by
        rw [show (fun z ↦ MvPolynomial.eval z (c mu • grnNormEsymmPart n ℂ r mu)) =
            fun z ↦ c mu * MvPolynomial.eval z (grnNormEsymmPart n ℂ r mu) from
              funext fun z ↦ by simp [MvPolynomial.smul_eq_C_mul],
          grnSymmDiffOp_smul, cor_cor8_grnSymmDiffOp_grnNormEsymmPart hr hd mu
            (fun _ hrp ↦ (mu.le_of_mem_parts hrp).trans hkn) hx]
        rcases lt_trichotomy (maxPart mu) d with hlt | heq | hbig
        · rw [Finset.sum_eq_zero fun h hh ↦ hza mu h (by have := (Finset.mem_Icc.mp hh).1; omega)]
          simp [Nat.ne_of_lt hlt]
        · rw [Finset.sum_eq_single d]
          · simp [heq, MvPolynomial.smul_eq_C_mul, mul_assoc]
          · intro h hh _; exact hza mu h (by have := (Finset.mem_Icc.mp hh).1; omega)
          · intro hmiss; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hdk⟩) hmiss
        · simp [Nat.ne_of_gt hbig, hgt mu hbig]
      simp_rw [hterm] at hzero; rwa [Finset.sum_filter]
    let S := Finset.univ.filter (fun mu : k.Partition ↦ maxPart mu = d)
    have hinj : Function.Injective (fun mu : {mu : k.Partition // mu ∈ S} ↦
        partitionReplace₀ mu.1 d d) := fun mu₁ mu₂ heq ↦ by
      dsimp only at heq
      have hm₁ : d ∈ mu₁.1.parts := (Finset.mem_filter.mp mu₁.2).2 ▸ maxPart_mem hk mu₁.1
      have hm₂ : d ∈ mu₂.1.parts := (Finset.mem_filter.mp mu₂.2).2 ▸ maxPart_mem hk mu₂.1
      rw [partitionReplace₀_of_mem mu₁.1 le_rfl hm₁,
        partitionReplace₀_of_mem mu₂.1 le_rfl hm₂] at heq
      have hp := congrArg Nat.Partition.parts heq
      simp only [partitionReplace_parts_grn, ↓reduceIte] at hp
      apply Subtype.ext; ext m; rw [← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, hp]
    have hc_eq := Fintype.linearIndependent_iff.mp ((grnNormEsymmPart_linearIndependent (n := n)
      (k := k - d) ((Nat.sub_le k d).trans hkn) hr).comp _ hinj)
      (fun mu : {mu : k.Partition // mu ∈ S} ↦ c mu.1 * (mu.1.parts.count d : ℂ))
      ((Finset.sum_coe_sort S _).trans hpoly)
      ⟨lam, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩⟩
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      (Multiset.count_pos.mpr (hlam ▸ maxPart_mem hk lam)))) hc_eq
  have hc_zero : ∀ m : ℕ, ∀ lam : k.Partition, k - maxPart lam = m → c lam = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
      intro lam hm; subst hm
      exact hc_step (maxPart lam) (lam.parts_pos (maxPart_mem hk lam))
        (lam.le_of_mem_parts (maxPart_mem hk lam)) (fun mu hbig ↦ by
          have := mu.le_of_mem_parts (maxPart_mem hk mu)
          exact ih (k - maxPart mu) (by omega) mu rfl) lam rfl
  exact sub_eq_zero.mp (hq_expand.trans (Finset.sum_eq_zero fun lam _ ↦ by
    rw [hc_zero (k - maxPart lam) lam rfl, zero_smul]))

/-- Uniqueness over $\mathbb{Q}$: any polynomial $p \in \mathbb{Q}[x]$ whose complexification is
$G(r, n)$-invariant, homogeneous of degree $r k$ ($1 \le k \le n$, $1 \le r$), and satisfies
$\mathcal{D}_d p = \delta_{d, k}$ on $\Omega'$ for $1 \le d \le n$ equals `grnDualCoord n k r ℚ`.
-/
theorem thm_main_unique_rat {n k r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hr : 1 ≤ r)
    {p : MvPolynomial (Fin n) ℚ}
    (hp_inv : IsGrnInvariantPoly n r (MvPolynomial.map (algebraMap ℚ ℂ) p))
    (hp_hom : p.IsHomogeneous (r * k))
    (hp_diff : ∀ d : ℕ, 1 ≤ d → d ≤ n → ∀ x ∈ distinctPowDomain n r,
      grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (MvPolynomial.map (algebraMap ℚ ℂ) p)) x =
        if d = k then 1 else 0) :
    p = grnDualCoord n k r ℚ :=
  MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    ((thm_main_unique_triangular hk hkn hr hp_inv (hp_hom.map (algebraMap ℚ ℂ)) hp_diff).trans
      (map_grnDualCoord n k r ℂ).symm)

end DirectTriangularProof

section BellPolynomialIdentity

private lemma prod_map_C_mul_X_pow {S : Type*} [CommSemiring S] (x : ℕ → S) (m : Multiset ℕ) :
    (m.map fun j ↦ Polynomial.C (x j) * Polynomial.X ^ j).prod =
      Polynomial.C (m.map x).prod * Polynomial.X ^ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, map_mul, pow_add]
    ring

private lemma sum_Icc_count_eq_card_partition {k : ℕ} (lam : k.Partition) :
    ∑ h ∈ Finset.Icc 1 k, lam.parts.count h = lam.parts.card := by
  classical
  have hsub : lam.parts.toFinset ⊆ Finset.Icc 1 k := fun p hp ↦ Finset.mem_Icc.mpr
    ⟨lam.parts_pos (Multiset.mem_toFinset.mp hp), lam.le_of_mem_parts (Multiset.mem_toFinset.mp hp)⟩
  rw [← Multiset.toFinset_sum_count_eq lam.parts]
  exact (Finset.sum_subset hsub fun p _ hp ↦ Multiset.count_eq_zero.mpr
    (mt Multiset.mem_toFinset.mpr hp)).symm

private lemma countPerms_partition_spec {k : ℕ} (lam : k.Partition) :
    (∏ h ∈ Finset.Icc 1 k, (lam.parts.count h).factorial) * lam.parts.countPerms =
      lam.parts.card.factorial := by
  have hsupp : lam.parts.toFinsupp.support ⊆ Finset.Icc 1 k := fun p hp ↦ by
    have hmem : p ∈ lam.parts := Multiset.count_ne_zero.mp
      (by simpa [Multiset.toFinsupp_apply] using Finsupp.mem_support_iff.mp hp)
    exact Finset.mem_Icc.mpr ⟨lam.parts_pos hmem, lam.le_of_mem_parts hmem⟩
  have hspec := Nat.multinomial_spec (Finset.Icc 1 k) lam.parts.toFinsupp
  rw [Finsupp.multinomial_of_support_subset hsupp] at hspec
  simpa [Multiset.countPerms, Multiset.toFinsupp_apply, sum_Icc_count_eq_card_partition lam] using
    hspec

private lemma partition_card_mem_Icc {k : ℕ} (hk : 1 ≤ k) (lam : k.Partition) :
    lam.parts.card ∈ Finset.Icc 1 k := by
  have hle : ∀ m : Multiset ℕ, (∀ p ∈ m, 1 ≤ p) → m.card ≤ m.sum := fun m ↦
    Multiset.induction_on m (by simp) fun a m ih hm ↦ by
      rw [Multiset.card_cons, Multiset.sum_cons]
      have ha := hm a (Multiset.mem_cons_self a m)
      have hm' := ih fun p hp ↦ hm p (Multiset.mem_cons_of_mem hp); omega
  have hpos : 1 ≤ lam.parts.card := Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp fun h0 ↦ by
    have hs := lam.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega)
  exact Finset.mem_Icc.mpr
    ⟨hpos, (hle lam.parts fun _ hp ↦ lam.parts_pos hp).trans_eq lam.parts_sum⟩

private lemma ordBellPoly_eq_sum_partition {k t : ℕ} {S : Type*} [CommSemiring S] (x : ℕ → S) :
    ordBellPoly k t x =
      ∑ lam ∈ (Finset.univ : Finset k.Partition).filter (fun lam ↦ lam.parts.card = t),
        (lam.parts.countPerms : S) * (lam.parts.map x).prod := by
  classical
  let f : ℕ → Polynomial S := fun m ↦ Polynomial.C (x m) * Polynomial.X ^ m
  rw [← Polynomial.coeff_pow_sum_Icc_of_le x le_rfl t, Finset.sum_pow f t,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ μ ∈ (Finset.Icc 1 k).sym t,
      ((μ.val.countPerms : Polynomial S) * (μ.val.map f).prod).coeff k =
        if μ.val.sum = k then (μ.val.countPerms : S) * (μ.val.map x).prod else 0 := fun μ _ ↦ by
    rw [prod_map_C_mul_X_pow, ← mul_assoc, ← map_natCast Polynomial.C, ← map_mul]
    simp only [Polynomial.coeff_C_mul_X_pow, eq_comm (a := k)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_bij (fun μ hμ ↦ ⟨μ.val, fun hp ↦ (Finset.mem_Icc.mp
      (Finset.mem_sym_iff.mp (Finset.mem_filter.mp hμ).1 _ hp)).1, (Finset.mem_filter.mp hμ).2⟩)
    (fun μ hμ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, μ.2⟩)
    (fun μ₁ _ μ₂ _ heq ↦ Subtype.ext (congrArg Nat.Partition.parts heq)) (fun lam hlam ↦ ?_)
    (fun _ _ ↦ rfl)
  refine ⟨⟨lam.parts, (Finset.mem_filter.mp hlam).2⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_sym_iff.mpr fun p hp ↦
      Finset.mem_Icc.mpr ⟨lam.parts_pos hp, lam.le_of_mem_parts hp⟩, lam.parts_sum⟩, ?_⟩
  ext m; rfl

private lemma sum_dualCoeff_prod_eq_ordBellPoly {k : ℕ} (R : Type*) [Field R] [CharZero R]
    {A : Type*} [CommRing A] [Algebra R A] (hk : 1 ≤ k) (x : ℕ → A) :
    ∑ lam : k.Partition, dualCoeff k R lam • (lam.parts.map x).prod =
      - ∑ t ∈ Finset.Icc 1 k, (t : R)⁻¹ • ordBellPoly k t (fun m ↦ -x m) := by
  have hneg_smul : ∀ t : ℕ, t ∈ Finset.Icc 1 k →
      -((t : R)⁻¹ • ordBellPoly k t (fun m ↦ -x m)) =
        ((-1 : R) ^ (t - 1) * (t : R)⁻¹) • ordBellPoly k t x := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hpow : ordBellPoly k t (fun m ↦ -x m) = (-1 : A) ^ t * ordBellPoly k t x := by
      rw [show (fun m ↦ -x m) = fun m ↦ (-1 : A) * x m from
        funext fun m ↦ neg_eq_neg_one_mul (x m), ordBellPoly_smul]
    have hneg_pow : -((-1 : A) ^ t) = (-1 : A) ^ (t - 1) := by
      calc -((-1 : A) ^ t) = -((-1 : A) ^ (t - 1 + 1)) := by rw [Nat.sub_add_cancel ht1]
        _ = -((-1 : A) ^ (t - 1) * (-1 : A)) := by rw [pow_succ]
        _ = (-1 : A) ^ (t - 1) := by ring
    rw [hpow, ← smul_neg, show -((-1 : A) ^ t * ordBellPoly k t x) =
        ((-1 : R) ^ (t - 1)) • ordBellPoly k t x from by
      rw [Algebra.smul_def, map_pow, map_neg, map_one, ← neg_mul, hneg_pow],
      smul_smul, mul_comm]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun t ht ↦ hneg_smul t ht,
    (Finset.sum_fiberwise_of_maps_to (fun lam _ ↦ partition_card_mem_Icc hk lam) _).symm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  rw [ordBellPoly_eq_sum_partition, Finset.smul_sum]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  have hcard : lam.parts.card = t := (Finset.mem_filter.mp hlam).2
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R, smul_smul]; congr 1
  have hspec : (∏ h ∈ Finset.Icc 1 k, ((lam.parts.count h).factorial : R)) *
      (lam.parts.countPerms : R) = (t.factorial : R) := by
    exact_mod_cast (hcard ▸ countPerms_partition_spec lam)
  have hprod_ne : (∏ h ∈ Finset.Icc 1 k, ((lam.parts.count h).factorial : R)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ht_ne : (t : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcp : (lam.parts.countPerms : R) =
      (t.factorial : R) / ∏ h ∈ Finset.Icc 1 k, ((lam.parts.count h).factorial : R) :=
    eq_div_of_mul_eq hprod_ne ((mul_comm _ _).trans hspec)
  have hfac : (t.factorial : R) = (t : R) * ((t - 1).factorial : R) := by
    rw [← Nat.mul_factorial_pred (by omega : t ≠ 0), Nat.cast_mul]
  rw [dualCoeff_def, hcard, hcp, hfac]; field_simp [ht_ne, hprod_ne]

/-- Partial ordinary Bell polynomial expression on the $y$-side: for $1 \le k$ and any
characteristic-zero field $R$,
$u_k = -\sum_{t=1}^k \frac{1}{t} \widehat{B}_{k, t}(-\tilde{e}_1, \dots, -\tilde{e}_{k-t+1})$. -/
theorem dualSymmY_eq_ordBellPoly (n k : ℕ) (R : Type*) [Field R] [CharZero R] (hk : 1 ≤ k) :
    dualSymmY n k R =
      - ∑ t ∈ Finset.Icc 1 k, (t : R)⁻¹ • ordBellPoly k t (fun m ↦ -normEsymm n R m) := by
  rw [dualSymmY_def]
  simp_rw [normEsymmPart_def]
  exact sum_dualCoeff_prod_eq_ordBellPoly R hk (normEsymm n R)

/-- Partial ordinary Bell polynomial expression on the $x$-side: for $1 \le k$ and any
characteristic-zero field $R$,
$U_k = -\sum_{t=1}^k \frac{1}{t} \widehat{B}_{k, t}(-\widetilde{E}_1, \dots,
-\widetilde{E}_{k-t+1})$. -/
theorem grnDualCoord_eq_ordBellPoly (n k r : ℕ) (R : Type*) [Field R] [CharZero R] (hk : 1 ≤ k) :
    grnDualCoord n k r R =
      - ∑ t ∈ Finset.Icc 1 k, (t : R)⁻¹ • ordBellPoly k t (fun m ↦ -grnNormEsymm n R r m) := by
  rw [grnDualCoord_def]
  simp_rw [grnNormEsymmPart_def, normEsymmPart_def, map_multiset_prod, Multiset.map_map,
    Function.comp_def, ← grnNormEsymm_def]
  exact sum_dualCoeff_prod_eq_ordBellPoly R hk (grnNormEsymm n R r)

end BellPolynomialIdentity

end Papers.arxiv_2608_18139

end
