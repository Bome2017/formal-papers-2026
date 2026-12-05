module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23887.TypeDSpectrum

/-!
# Source Discrepancy Counterexamples and Impossibility Proofs

This module formalizes compiling counterexamples on the canonical complex type-$D_{2n}$ root
system `typeDRootSystem n hn` ($n \ge 2$) and `B : (typeDRootSystem n hn).InvariantForm` for the
two compiled-source discrepancies in Martin T. Luu, *Weyl orbit particles*
(`arXiv:2606.23887`, `JPA-Toda-mathematics-revised.tex`):

1. **Bipartition sign of $\beta$ for even $n$** (`JPA-Toda-mathematics-revised.tex:434`): assigning
   $c_\beta = +1$ (putting $\beta$ in $\sigma_+$) when $n \ge 2$ is even breaks orthogonality
   (`K(\beta, \alpha_{n-1}) = -1 \ne 0` and `K(\beta, \alpha_{n+1}) = 1 \ne 0`) and causes the
   Carter--Weyl vector built from $\mathbf{v}_2$ with naive sign $c_\beta = +1$ to fail to lie in
   the $e^{i\pi/n}$-eigenspace of $\sigma$.
2. **Non-constant spectrum of $D_{2n}(a_{n-1})_{\mathbf{II}}$**
   (`JPA-Toda-mathematics-revised.tex:87,560-576`): `typeDLambda2` ($2\mathbf{v}_2$) has
   Weyl-orbit value `0` on $\alpha_{n+1}, \dots, \alpha_{2n-1}$ and `2\sin(k\pi/(2n))` on
   $\alpha_1, \dots, \alpha_{n-1}$; moreover, no eigenvector $\Lambda$ in the
   $e^{i\pi/n}$-eigenspace of any conjugate $\sigma' = \mu \sigma \mu^{-1}$ can have constant
   nonzero Weyl-orbit value across all $4n - 2$ orbits.

## Main declarations

* `Papers.arxiv_2606_23887.typeDCarterNaiveIsPlus`,
  `Papers.arxiv_2606_23887.typeD_naive_isPlus_not_ortho`,
  `Papers.arxiv_2606_23887.typeD_naive_isPlus_no_carterRoots`,
  `Papers.arxiv_2606_23887.typeD_naive_lambda2_not_mem_eigenspace`: refutation of $c_\beta = +1$
  for all even $n \ge 2$ (and concrete specialization `typeD_naive_counterexample_n_two`).
* `Papers.arxiv_2606_23887.typeDLambda2_not_constant_one`,
  `Papers.arxiv_2606_23887.typeDLambda2_counterexample_n_two`: refutation of the constant
  `1 \times (4n - 2)` claim for `typeDLambda2`.
* `Papers.arxiv_2606_23887.typeD_no_constant_orbitValue`,
  `Papers.arxiv_2606_23887.typeD_no_unit_orbitSpectrum`: impossibility of constant nonzero
  Weyl-orbit value (in particular `1`) for any eigenvector in the $e^{i\pi/n}$-eigenspace of any
  conjugate $\sigma' = \mu \sigma \mu^{-1}$ for all $n \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open Complex RootPairing TauCeti TauCeti.DynkinType

private abbrev eVec {m : ℕ} (k : Fin m) : Fin m → ℤ := Pi.single k 1

/-! ### 1. Counterexamples for Even-$n$ Bipartition Sign $c_\beta = +1$ (Line 434) -/

section EvenBetaSignErratum

/-- Naive bipartition predicate placing `\beta` (`i = n`) in `\sigma_+` (`true`) for all `n >= 2`
(`JPA-Toda-mathematics-revised.tex:434`). -/
def typeDCarterNaiveIsPlus (n : ℕ) (i : Fin (2 * n)) : Bool :=
  if i.val < n then decide (i.val % 2 = 0)
  else if i.val = n then true
  else decide (i.val % 2 = 1)

/-- Sign `±1` associated with `typeDCarterNaiveIsPlus`. -/
def typeDCarterNaiveSign (n : ℕ) (i : Fin (2 * n)) : ℂ :=
  if typeDCarterNaiveIsPlus n i then 1 else -1

/-- Naive Carter--Weyl vector built from `2 * typeDV2` using `typeDCarterNaiveIsPlus`. -/
noncomputable def typeDNaiveLambda2 (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    Fin (DynkinType.D (2 * n)).rank → ℂ :=
  (typeDRootSqLen n hn B)⁻¹ •
    ((Complex.I * (Real.sin (Real.pi / (2 * n)) : ℂ))⁻¹ •
      ∑ j : Fin (Module.finrank ℂ (Fin (DynkinType.D (2 * n)).rank → ℂ)),
        ((2 * typeDV2 n (Fin.cast (typeDRank_eq n) j)) *
            Complex.exp (typeDCarterNaiveSign n (Fin.cast (typeDRank_eq n) j) *
              (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I)) •
          (typeDRootSystem n hn).root (typeDCarterIdx n hn (Fin.cast (typeDRank_eq n) j)))

/-- For every even `n >= 2`, the naive bipartition gives `\beta` and `\alpha_{n-1}` (as well as
`\alpha_{n+1}`) the same `+` sign, while their root pairings are `-1 \ne 0` and `1 \ne 0`. -/
theorem typeD_naive_isPlus_not_ortho {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    (typeDCarterNaiveIsPlus n ⟨n, by omega⟩ = typeDCarterNaiveIsPlus n ⟨n - 2, by omega⟩ ∧
      (typeDRootSystem n hn).pairing (typeDCarterIdx n hn ⟨n, by omega⟩)
        (typeDCarterIdx n hn ⟨n - 2, by omega⟩) = -1) ∧
    (typeDCarterNaiveIsPlus n ⟨n, by omega⟩ = typeDCarterNaiveIsPlus n ⟨n + 1, by omega⟩ ∧
      (typeDRootSystem n hn).pairing (typeDCarterIdx n hn ⟨n, by omega⟩)
        (typeDCarterIdx n hn ⟨n + 1, by omega⟩) = 1) := by
  have hs1 : typeDCarterNaiveIsPlus n ⟨n, by omega⟩ =
      typeDCarterNaiveIsPlus n ⟨n - 2, by omega⟩ := by
    simp [typeDCarterNaiveIsPlus, show n - 2 < n by omega, show (n - 2) % 2 = 0 by omega]
  have hs2 : typeDCarterNaiveIsPlus n ⟨n, by omega⟩ =
      typeDCarterNaiveIsPlus n ⟨n + 1, by omega⟩ := by
    simp [typeDCarterNaiveIsPlus, show ¬ n + 1 < n by omega, show (n + 1) % 2 = 1 by omega]
  have hp1 : (typeDRootSystem n hn).pairing (typeDCarterIdx n hn ⟨n, by omega⟩)
      (typeDCarterIdx n hn ⟨n - 2, by omega⟩) = -1 := by
    rw [typeDCarterIdx_n, typeDCarterIdx_lt n hn (k := n - 2) (by omega),
      typeDRootSystem_pairing_eq_dotProduct, typeDRootEquiv_typeDBeta,
      typeDSimpleIdx_vec_of_lt n hn (k := n - 2) (by omega)]
    change (((eVec ⟨n - 1, by omega⟩ + eVec ⟨n, by omega⟩) ⬝ᵥ
      (eVec ⟨n - 2, by omega⟩ - eVec ⟨n - 2 + 1, by omega⟩) : ℤ) : ℂ) = -1
    have h9 : (⟨n - 2 + 1, by omega⟩ : Fin (2 * n)) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h9]
    have hne1 : (⟨n - 1, by omega⟩ : Fin (2 * n)) ≠ ⟨n - 2, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hne2 : (⟨n, by omega⟩ : Fin (2 * n)) ≠ ⟨n - 2, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hne3 : (⟨n, by omega⟩ : Fin (2 * n)) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp only [eVec, add_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply,
      hne1, hne2, hne3, ↓reduceIte]
    norm_num
  have hp2 : (typeDRootSystem n hn).pairing (typeDCarterIdx n hn ⟨n, by omega⟩)
      (typeDCarterIdx n hn ⟨n + 1, by omega⟩) = 1 := by
    rw [typeDCarterIdx_n, typeDCarterIdx_gt n hn (k := n + 1) (by omega) (by omega),
      typeDRootSystem_pairing_eq_dotProduct, typeDRootEquiv_typeDBeta,
      typeDSimpleIdx_vec_of_lt n hn (k := n + 1 - 1) (by omega)]
    change (((eVec ⟨n - 1, by omega⟩ + eVec ⟨n, by omega⟩) ⬝ᵥ
      (eVec ⟨n + 1 - 1, by omega⟩ - eVec ⟨n + 1 - 1 + 1, by omega⟩) : ℤ) : ℂ) = 1
    have h1 : (⟨n + 1 - 1, by omega⟩ : Fin (2 * n)) = ⟨n, by omega⟩ := Fin.ext rfl
    have h2 : (⟨n + 1 - 1 + 1, by omega⟩ : Fin (2 * n)) = ⟨n + 1, by omega⟩ :=
      Fin.ext rfl
    rw [h1, h2]
    have hne1 : (⟨n - 1, by omega⟩ : Fin (2 * n)) ≠ ⟨n, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨n - 1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hne3 : (⟨n, by omega⟩ : Fin (2 * n)) ≠ ⟨n + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [eVec, add_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply,
      hne1, hne2, hne3, ↓reduceIte]
    norm_num
  exact ⟨⟨hs1, hp1⟩, ⟨hs2, hp2⟩⟩

/-- No `CarterRoots` structure exists on `(typeDRootSystem n hn, typeDSigma n hn)` using
`typeDCarterIdx n hn` and `typeDCarterNaiveIsPlus n` when `n >= 2` is even. -/
theorem typeD_naive_isPlus_no_carterRoots {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    ¬ ∃ cr : CarterRoots (typeDRootSystem n hn) (typeDSigma n hn),
      (∀ j, cr.idx j = typeDCarterIdx n hn (Fin.cast (typeDRank_eq n) j)) ∧
      (∀ j, cr.isPlus j = typeDCarterNaiveIsPlus n (Fin.cast (typeDRank_eq n) j)) := by
  rintro ⟨cr, hidx, hisPlus⟩
  let i : Fin (Module.finrank ℂ (Fin (DynkinType.D (2 * n)).rank → ℂ)) :=
    Fin.cast (typeDRank_eq n).symm ⟨n, by omega⟩
  let j : Fin (Module.finrank ℂ (Fin (DynkinType.D (2 * n)).rank → ℂ)) :=
    Fin.cast (typeDRank_eq n).symm ⟨n + 1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val ((Fin.cast_injective _) h)
    dsimp at hv; omega
  have hortho := cr.ortho_of_eq hij (by
    rw [hisPlus, hisPlus]
    simp only [i, j, Fin.cast_cast, Fin.cast_eq_self]
    exact (typeD_naive_isPlus_not_ortho hn heven).2.1)
  rw [hidx, hidx] at hortho
  simp only [i, j, Fin.cast_cast, Fin.cast_eq_self] at hortho
  rw [(typeD_naive_isPlus_not_ortho hn heven).2.2] at hortho
  exact one_ne_zero hortho

private lemma beta_root_notMem_eigenspace (n : ℕ) (hn : 2 ≤ n) :
    (typeDRootSystem n hn).root (typeDBeta n hn) ∉
      Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn))
        (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)) := by
  intro hmem
  rw [Module.End.mem_eigenspace_iff] at hmem
  change typeDSigma n hn • (typeDRootSystem n hn).root (typeDBeta n hn) =
    Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) •
      (typeDRootSystem n hn).root (typeDBeta n hn) at hmem
  rw [(typeDRootSystem n hn).weylGroup_apply_root] at hmem
  let coord : Fin (2 * n) := ⟨n - 2, by omega⟩
  let coord' : Fin (DynkinType.D (2 * n)).rank := coord
  have hcoord := congrFun hmem coord'
  have hreal : ((typeDRootSystem n hn).root
      ((typeDRootSystem n hn).weylGroupToPerm (typeDSigma n hn) (typeDBeta n hn)) coord').im =
      0 := by
    change ((typeDRootSystem n hn).root
      ((typeDRootSystem n hn).weylGroupToPerm (typeDSigma n hn) (typeDBeta n hn)) coord).im = 0
    rw [typeDRootSystem_root_apply]
    exact Complex.intCast_im _
  have hbeta : (typeDRootSystem n hn).root (typeDBeta n hn) coord' = (-1 : ℂ) := by
    change (typeDRootSystem n hn).root (typeDBeta n hn) coord = (-1 : ℂ)
    rw [typeDRootSystem_root_apply, typeDRootEquiv_typeDBeta,
      typeDSimpleRoot_of_add_one_lt (by omega) (i := coord) (by dsimp [coord]; omega)]
    change (((eVec ⟨n - 1, by omega⟩ + eVec ⟨n, by omega⟩) ⬝ᵥ
      (eVec coord - eVec ⟨coord.val + 1, by dsimp [coord]; omega⟩) : ℤ) : ℂ) = -1
    have h1 : (⟨coord.val + 1, by dsimp [coord]; omega⟩ : Fin (2 * n)) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp [coord]; omega)
    rw [h1]
    have hne1 : (⟨n - 1, by omega⟩ : Fin (2 * n)) ≠ coord := by
      simp [coord, Fin.ext_iff]; omega
    have hne2 : (⟨n, by omega⟩ : Fin (2 * n)) ≠ coord := by
      simp [coord, Fin.ext_iff]; omega
    have hne3 : (⟨n, by omega⟩ : Fin (2 * n)) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp only [eVec, add_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply,
      hne1, hne2, hne3, ↓reduceIte]
    norm_num
  have him_rhs : (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) •
      (typeDRootSystem n hn).root (typeDBeta n hn) coord').im =
      -Real.sin (Real.pi / n) := by
    rw [hbeta, smul_eq_mul, mul_neg_one, Complex.neg_im, Complex.exp_mul_I, Complex.add_im,
      ← Complex.ofReal_cos, Complex.ofReal_im, zero_add, mul_comm _ Complex.I,
      Complex.I_mul_im, ← Complex.ofReal_sin, Complex.ofReal_re]
  have him_eq : (0 : ℝ) = -Real.sin (Real.pi / n) := by
    have hpi := congrArg Complex.im hcoord
    change _ = ((Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) •
      (typeDRootSystem n hn).root (typeDBeta n hn)) coord').im at hpi
    rw [hreal, Pi.smul_apply] at hpi
    exact hpi.trans him_rhs
  have hsin_pos : 0 < Real.sin (Real.pi / n) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact div_lt_self Real.pi_pos hn1
  linarith

/-- For every even `n >= 2` and every `B : (typeDRootSystem n hn).InvariantForm`, the naive
Carter--Weyl vector `typeDNaiveLambda2 n hn B` built with `c_\beta = +1` is not in the
`e^{i\pi / n}`-eigenspace of `typeDSigma n hn`. -/
theorem typeD_naive_lambda2_not_mem_eigenspace {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0)
    (B : (typeDRootSystem n hn).InvariantForm) :
    typeDNaiveLambda2 n hn B ∉
      Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn))
        (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)) := by
  intro hmem
  let jβ : Fin (Module.finrank ℂ (Fin (DynkinType.D (2 * n)).rank → ℂ)) :=
    Fin.cast (typeDRank_eq n).symm ⟨n, by omega⟩
  have hdiff : typeDNaiveLambda2 n hn B - typeDLambda2 n hn B =
      ((typeDRootSqLen n hn B)⁻¹ * (Complex.I * (Real.sin (Real.pi / (2 * n)) : ℂ))⁻¹ *
        (Complex.exp ((((Real.pi / n : ℝ) / 4 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((((Real.pi / n : ℝ) / 4 : ℝ) : ℂ) * Complex.I)))) •
        (typeDRootSystem n hn).root (typeDBeta n hn) := by
    dsimp only [typeDNaiveLambda2]
    rw [typeDLambda2_def, ← smul_sub, ← smul_sub]
    change _ • (_ • (∑ j, _ - (typeDCarterRoots n hn).carterWeylFun (Real.pi / n) _)) = _
    rw [CarterRoots.carterWeylFun_apply, ← Finset.sum_sub_distrib]
    have hsingle : ∀ j : Fin (Module.finrank ℂ (Fin (DynkinType.D (2 * n)).rank → ℂ)),
        ((2 * typeDV2 n (Fin.cast (typeDRank_eq n) j)) *
            Complex.exp (typeDCarterNaiveSign n (Fin.cast (typeDRank_eq n) j) *
              (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I)) •
          (typeDRootSystem n hn).root (typeDCarterIdx n hn (Fin.cast (typeDRank_eq n) j)) -
        ((2 * typeDV2 n (Fin.cast (typeDRank_eq n) j)) *
            Complex.exp ((typeDCarterRoots n hn).sign j *
              (((Real.pi / n : ℝ) : ℂ) / 4) * Complex.I)) •
          (typeDRootSystem n hn).root ((typeDCarterRoots n hn).idx j) =
        if j = jβ then
          (Complex.exp ((((Real.pi / n : ℝ) / 4 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-((((Real.pi / n : ℝ) / 4 : ℝ) : ℂ) * Complex.I))) •
            (typeDRootSystem n hn).root (typeDBeta n hn)
        else 0 := by
      intro j
      have hidx : (typeDCarterRoots n hn).idx j =
          typeDCarterIdx n hn (Fin.cast (typeDRank_eq n) j) := rfl
      rw [hidx]
      by_cases hj : j = jβ
      · subst hj
        have hcast : Fin.cast (typeDRank_eq n) jβ = ⟨n, by omega⟩ :=
          Fin.ext rfl
        have hv : 2 * typeDV2 n ⟨n, by omega⟩ = 1 := by
          rw [typeDV2_n n hn]; norm_num
        have hs1 : typeDCarterNaiveSign n ⟨n, by omega⟩ = 1 := by
          simp [typeDCarterNaiveSign, typeDCarterNaiveIsPlus]
        have hs2 : (typeDCarterRoots n hn).sign jβ = -1 := by
          rw [CarterRoots.sign_def, show jβ = Fin.cast (typeDRank_eq n).symm ⟨n, by omega⟩ from rfl,
            typeDCarterRoots_isPlus, typeDCarterIsPlus_def]
          simp [heven]
        simp only [↓reduceIte, hcast, hv, hs1, hs2, one_mul, neg_mul,
          typeDCarterIdx_n n hn, ← sub_smul]
        congr 1; congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
      · have hk_ne : (Fin.cast (typeDRank_eq n) j).val ≠ n := by
          intro h
          apply hj
          exact Fin.ext (show j.val = jβ.val from h)
        have hbool : typeDCarterNaiveIsPlus n (Fin.cast (typeDRank_eq n) j) =
            (typeDCarterRoots n hn).isPlus j := by
          have hr : (typeDCarterRoots n hn).isPlus j =
              typeDCarterIsPlus n (Fin.cast (typeDRank_eq n) j) := rfl
          rw [hr, typeDCarterNaiveIsPlus, typeDCarterIsPlus_def]
          by_cases h1 : (Fin.cast (typeDRank_eq n) j).val < n
          · simp only [h1, ↓reduceIte]
          · simp only [h1, hk_ne, ↓reduceIte]
        have hs_eq : typeDCarterNaiveSign n (Fin.cast (typeDRank_eq n) j) =
            (typeDCarterRoots n hn).sign j := by
          rw [typeDCarterNaiveSign, CarterRoots.sign_def, hbool]
        simp only [hj, ↓reduceIte, hs_eq, sub_self]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul]
    congr 1
    ring
  have hmem_diff : typeDNaiveLambda2 n hn B - typeDLambda2 n hn B ∈
      Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn))
        (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)) :=
    Submodule.sub_mem _ hmem (typeDLambda2_mem_eigenspace n hn B)
  rw [hdiff] at hmem_diff
  have hexp_diff : Complex.exp ((((Real.pi / n : ℝ) / 4 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((((Real.pi / n : ℝ) / 4 : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin ((Real.pi / n) / 4) : ℂ) := by
    rw [Complex.exp_mul_I, CarterRoots.exp_neg_mul_I_eq, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  have hsin4_pos : 0 < Real.sin ((Real.pi / n) / 4) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have h4 : (1 : ℝ) < 4 * n := by exact_mod_cast (by omega : 1 < 4 * n)
    rw [show (Real.pi / n) / 4 = Real.pi / (4 * n) by ring]
    exact div_lt_self Real.pi_pos h4
  have hc_ne : (typeDRootSqLen n hn B)⁻¹ * (Complex.I * (Real.sin (Real.pi / (2 * n)) : ℂ))⁻¹ *
      (Complex.exp ((((Real.pi / n : ℝ) / 4 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((((Real.pi / n : ℝ) / 4 : ℝ) : ℂ) * Complex.I))) ≠ 0 := by
    rw [hexp_diff]
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (typeDRootSqLen_ne_zero n hn B))
      (inv_ne_zero (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (sin_pi_div_two_mul_ne_zero hn))))) ?_
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin4_pos.ne')
  exact beta_root_notMem_eigenspace n hn ((Submodule.smul_mem_iff _ hc_ne).mp hmem_diff)

/-- Concrete `n = 2` (`D_4`) counterexample to the `c_\beta = +1` assignment at
`JPA-Toda-mathematics-revised.tex:434`: both Carter-root orthogonality and the eigenspace condition
fail on `typeDRootSystem 2 (by decide)`. -/
theorem typeD_naive_counterexample_n_two :
    (¬ ∃ cr : CarterRoots (typeDRootSystem 2 (by decide)) (typeDSigma 2 (by decide)),
      (∀ j, cr.idx j = typeDCarterIdx 2 (by decide) (Fin.cast (typeDRank_eq 2) j)) ∧
      (∀ j, cr.isPlus j = typeDCarterNaiveIsPlus 2 (Fin.cast (typeDRank_eq 2) j))) ∧
    typeDNaiveLambda2 2 (by decide) (typeDDefaultInvariantForm 2 (by decide)) ∉
      Module.End.eigenspace
        ((typeDRootSystem 2 (by decide)).weylGroupRootRep (typeDSigma 2 (by decide)))
        (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) :=
  ⟨typeD_naive_isPlus_no_carterRoots (by decide) rfl,
    typeD_naive_lambda2_not_mem_eigenspace (by decide) rfl
      (typeDDefaultInvariantForm 2 (by decide))⟩

end EvenBetaSignErratum

/-! ### 2. Refutation of Constant Spectrum `1 × (4n - 2)` for `D_{2n}(a_{n-1})_{II}` -/

section TypeDLambda2Erratum

/-- Explicit refutation of `JPA-Toda-mathematics-revised.tex:87,560-576` on `typeDLambda2` for all
`n >= 2` and every `B : (typeDRootSystem n hn).InvariantForm`: `typeDLambda2` takes value `0` on
`\alpha_{n+1}` and `2 \sin(\pi / (2n))` on `\alpha_1`, so its spectrum is never constant `1`. -/
theorem typeDLambda2_not_constant_one (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    weylOrbitValue B (typeDLambda2 n hn B) (typeDSimpleIdx n hn ⟨n, by omega⟩) = 0 ∧
      weylOrbitValue B (typeDLambda2 n hn B) (typeDSimpleIdx n hn ⟨0, by omega⟩) =
        2 * Real.sin (Real.pi / (2 * n)) ∧
      typeDOrbitSpectrum n hn B (typeDLambda2 n hn B) ≠ Multiset.replicate (4 * n - 2) 1 := by
  refine ⟨weylOrbitValue_typeDLambda2_simple_gt n hn B le_rfl (by omega), ?_, ?_⟩
  · simpa using weylOrbitValue_typeDLambda2_simple_lt n hn B (k := 0) (by omega)
  · intro heq
    have h0 := congrArg (Multiset.count (0 : ℝ)) heq
    rw [typeDOrbitSpectrum_typeDLambda2_count_zero n hn B, Multiset.count_replicate] at h0
    simp at h0
    omega

/-- Concrete `n = 2` (`D_4`) counterexample on `typeDDefaultInvariantForm 2` exhibiting the actual
six orbit values `[√2, 1, 0, 1, 1, 1]` of `typeDLambda2`. -/
theorem typeDLambda2_counterexample_n_two :
    let B := typeDDefaultInvariantForm 2 (by decide)
    weylOrbitValue B (typeDLambda2 2 (by decide) B) (typeDSimpleIdx 2 (by decide) ⟨2, by decide⟩) =
      0 ∧
    weylOrbitValue B (typeDLambda2 2 (by decide) B) (typeDSimpleIdx 2 (by decide) ⟨0, by decide⟩) =
      2 * Real.sin (Real.pi / 4) ∧
    typeDOrbitSpectrum 2 (by decide) B (typeDLambda2 2 (by decide) B) ≠
      Multiset.replicate 6 1 := by
  have h := typeDLambda2_not_constant_one 2 (by decide) (typeDDefaultInvariantForm 2 (by decide))
  simpa [show 4 * 2 - 2 = 6 by rfl, show 2 * (2 : ℝ) = 4 by norm_num] using h

private lemma typeDLambda1_pairing_simple_one (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    B.form (typeDLambda1 n hn B)
        ((typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨1, by omega⟩)) =
      (tpow n (-3) - tpow n 5) / (2 * Complex.I) := by
  rw [typeDLambda1_pairing_simple_lt n hn B (k := 1) (by omega)]
  have ha : altSign 1 = -1 := rfl
  rw [ha]
  norm_num

private lemma tpow_two_four : tpow 2 4 = Complex.I := by
  simpa using tpow_two_mul_n 2 (by omega)

private lemma tpow_two_neg_four : tpow 2 (-4) = -Complex.I := by
  simpa using tpow_neg_two_mul_n 2 (by omega)

/-- For every `n >= 2`, every invariant form `B`, and every conjugate
`\sigma' = \mu \sigma \mu^{-1}`, no vector `\Lambda` in the `e^{i\pi / n}`-eigenspace of
`\sigma'` has constant nonzero Weyl-orbit value `c` across all roots (forces `c = 0` and
`\Lambda = 0`). -/
theorem typeD_no_constant_orbitValue (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (μ : (typeDRootSystem n hn).weylGroup)
    {lam : Fin (DynkinType.D (2 * n)).rank → ℂ}
    (hlam : lam ∈ Module.End.eigenspace
      ((typeDRootSystem n hn).weylGroupRootRep (μ * typeDSigma n hn * μ⁻¹))
      (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)))
    {c : ℝ}
    (hconst : ∀ r : Fin (DynkinType.D (2 * n)).numRoots, weylOrbitValue B lam r = c) :
    c = 0 ∧ lam = 0 := by
  let ζ : ℂ := Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)
  let x₀ := (weylConjEigenspaceEquiv (typeDRootSystem n hn) μ (typeDSigma n hn) ζ).symm
    ⟨lam, hlam⟩
  have hx₀_eq : lam = μ • x₀.1 := by
    have h := congrArg Subtype.val
      ((weylConjEigenspaceEquiv (typeDRootSystem n hn) μ (typeDSigma n hn) ζ).apply_symm_apply
        ⟨lam, hlam⟩)
    exact h.symm.trans (weylConjEigenspaceEquiv_apply _ _ _ _ x₀)
  have hconst0 : ∀ r : Fin (DynkinType.D (2 * n)).numRoots, weylOrbitValue B x₀.1 r = c := by
    intro r
    have hc := hconst ((typeDRootSystem n hn).weylGroupToPerm μ r)
    rw [hx₀_eq, weylOrbitValue_conj] at hc
    exact hc
  let a : ℂ := (typeDSigmaLambdaBasis n hn B).repr x₀ 0
  let b : ℂ := (typeDSigmaLambdaBasis n hn B).repr x₀ 1
  have hx₀_lin : x₀.1 = a • typeDLambda1 n hn B + b • typeDLambda2 n hn B := by
    have hsp := (typeDSigmaLambdaBasis n hn B).sum_repr x₀
    rw [Fin.sum_univ_two] at hsp
    have hval := congrArg Subtype.val hsp
    rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
      typeDSigmaLambdaBasis_zero, typeDSigmaLambdaBasis_one] at hval
    exact hval.symm
  have hpair : ∀ r : Fin (DynkinType.D (2 * n)).numRoots,
      ‖a * B.form (typeDLambda1 n hn B) ((typeDRootSystem n hn).root r) +
        b * B.form (typeDLambda2 n hn B) ((typeDRootSystem n hn).root r)‖ = c := by
    intro r
    have h := hconst0 r
    rw [weylOrbitValue_def, hx₀_lin, map_add, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hβ : ‖b‖ = c := by
    have h := hpair (typeDBeta n hn)
    have h1 : B.form (typeDLambda1 n hn B) ((typeDRootSystem n hn).root (typeDBeta n hn)) = 0 := by
      have hidx := typeDCarterIdx_n n hn
      rw [← hidx, typeDLambda1_pairing_carter, typeDV1_n n hn, mul_zero]
    rw [h1, mul_zero, zero_add, Complex.norm_mul, ← weylOrbitValue_def,
      weylOrbitValue_typeDLambda2_beta n hn B, mul_one] at h
    exact h
  have hab_zero : a = 0 ∧ b = 0 ∧ c = 0 := by
    rcases le_or_gt 3 n with hn3 | hn2
    · have hαn1 := hpair (typeDSimpleIdx n hn ⟨n, by omega⟩)
      have hαlast := hpair (typeDSimpleIdx n hn ⟨2 * n - 2, by omega⟩)
      rw [typeDLambda2_pairing_simple_gt n hn B le_rfl (by omega), mul_zero, add_zero,
        Complex.norm_mul, ← weylOrbitValue_def,
        weylOrbitValue_typeDLambda1_simple_gt n hn B le_rfl (by omega)] at hαn1
      rw [typeDLambda2_pairing_simple_gt n hn B (by omega) (by omega), mul_zero, add_zero,
        Complex.norm_mul, ← weylOrbitValue_def,
        weylOrbitValue_typeDLambda1_simple_gt n hn B (by omega) (by omega)] at hαlast
      have harg1 : (2 * (n : ℝ) - 1 - (n : ℕ)) * Real.pi / (2 * n) =
          ((n - 1 : ℕ) : ℝ) * Real.pi / (2 * n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      have harg2 : (2 * (n : ℝ) - 1 - (2 * n - 2 : ℕ)) * Real.pi / (2 * n) =
          ((1 : ℕ) : ℝ) * Real.pi / (2 * n) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [harg1] at hαn1
      rw [harg2] at hαlast
      have hs_lt : Real.sin (((1 : ℕ) : ℝ) * Real.pi / (2 * n)) <
          Real.sin (((n - 1 : ℕ) : ℝ) * Real.pi / (2 * n)) := by
        refine sin_orbit_strictMonoOn n hn ?_ ?_ (by omega)
        · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
        · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
      have ha_zero : a = 0 := by
        by_contra ha
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        linarith [mul_lt_mul_of_pos_left hs_lt ha_pos]
      have hc0 : c = 0 := by rw [← hαlast, ha_zero, norm_zero, zero_mul]
      have hb0 : b = 0 := by
        rw [hc0] at hβ
        exact norm_eq_zero.mp hβ
      exact ⟨ha_zero, hb0, hc0⟩
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      have hp1_a2 : B.form (typeDLambda1 2 hn B)
          ((typeDRootSystem 2 hn).root (typeDSimpleIdx 2 hn ⟨1, by omega⟩)) = -tpow 2 1 := by
        rw [typeDLambda1_pairing_simple_one 2 hn B,
          show (-3 : ℤ) = -4 + 1 by ring, show (5 : ℤ) = 4 + 1 by ring,
          tpow_add 2 (-4) 1, tpow_add 2 4 1, tpow_two_neg_four, tpow_two_four]
        have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
        field_simp [hI]
        ring
      have hp1_a3 : B.form (typeDLambda1 2 hn B)
          ((typeDRootSystem 2 hn).root (typeDSimpleIdx 2 hn ⟨2, by omega⟩)) =
          tpow 2 1 * (1 - Complex.I) / 2 := by
        have hidx : typeDCarterIdx 2 hn ⟨3, by omega⟩ = typeDSimpleIdx 2 hn ⟨2, by omega⟩ := by
          simpa using typeDCarterIdx_gt 2 hn (by omega : 2 < 3) (by omega : 3 < 2 * 2)
        rw [← hidx, typeDLambda1_pairing_carter, carterSign_cast_eq 2 hn ⟨3, by omega⟩]
        simp only [show ¬ 3 < 2 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
        have ha3 : altSign 3 = -1 := rfl
        have hs : -((-1 : ℤ) : ℂ) = 1 := by norm_num
        have hexp :
            Complex.exp (-(1 * (((Real.pi / ((2 : ℕ) : ℝ) : ℝ) : ℂ) / 4) * Complex.I)) =
              tpow 2 (-1) := by
          rw [tpow_def]; congr 1; push_cast; ring
        have hv : typeDV1 2 ⟨3, by omega⟩ =
            (tpow 2 2 - tpow 2 (-2)) / (2 * Complex.I) := by
          rw [typeDV1_gt 2 (by omega) (by omega)]
          have hs' : (Real.sin ((2 * ((2 : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) * Real.pi /
                (2 * ((2 : ℕ) : ℝ))) : ℂ) =
              (Real.sin (((1 : ℤ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ))) : ℂ) := by
            congr 2; norm_num
          rw [hs', sin_mul_pi_div_eq_tpow 2 1]
          simp
        rw [ha3, hs, one_mul, hexp, hv, mul_div_assoc', mul_sub, ← tpow_add, ← tpow_add,
          show (-1 : ℤ) + 2 = 1 by ring, show (-1 : ℤ) + (-2) = -4 + 1 by ring,
          tpow_add 2 (-4) 1, tpow_two_neg_four]
        have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
        field_simp [hI]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hp1_eta : B.form (typeDLambda1 2 hn B)
          ((typeDRootSystem 2 hn).root (typeDEta 2 hn 1 (by omega) (by omega))) =
          -Complex.I * (tpow 2 1 * (1 - Complex.I) / 2) := by
        rw [typeDLambda1_pairing_eta 2 hn B 1 (by omega) (by omega)]
        have ha0 : altSign (2 - 1 - 1) = 1 := rfl
        have ha2 : altSign 2 = 1 := rfl
        rw [ha0, ha2]
        have h1 : ((1 : ℤ) * (2 * ((2 - 1 : ℕ) : ℤ)) - 1 : ℤ) = 1 := by norm_num
        have h2 : ((1 : ℤ) * (2 * ((2 : ℕ) : ℤ) + 1) : ℤ) = 4 + 1 := by norm_num
        rw [h1, h2, tpow_add 2 4 1, tpow_two_four]
        have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
        field_simp [hI]
        ring_nf
        rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
        ring
      have hp2_beta : B.form (typeDLambda2 2 hn B)
          ((typeDRootSystem 2 hn).root (typeDBeta 2 hn)) = -tpow 2 1 := by
        rw [← typeDCarterIdx_n 2 hn, typeDLambda2_pairing_carter,
          carterSign_cast_eq 2 hn ⟨2, by omega⟩]
        simp only [lt_irrefl, ↓reduceIte]
        have ha2 : altSign 2 = 1 := rfl
        have hv : 2 * typeDV2 2 ⟨2, by omega⟩ = 1 := by rw [typeDV2_n 2 hn]; norm_num
        have hs : (-((1 : ℤ) : ℂ)) = -1 := by norm_num
        have hexp :
            Complex.exp (-((-1 : ℂ) * (((Real.pi / ((2 : ℕ) : ℝ) : ℝ) : ℂ) / 4) * Complex.I)) =
              tpow 2 1 := by
          rw [tpow_def]; congr 1; push_cast; ring
        rw [ha2, hs, hv, mul_one, hexp]
        ring
      have hp2_eta : B.form (typeDLambda2 2 hn B)
          ((typeDRootSystem 2 hn).root (typeDEta 2 hn 1 (by omega) (by omega))) =
          Complex.I * (-tpow 2 1) := by
        rw [typeDLambda2_pairing_eta 2 hn B 1 (by omega) (by omega)]
        have ha0 : altSign (2 - 1 - 1) = 1 := rfl
        rw [ha0]
        have h1 : ((1 : ℤ) * (2 * ((2 - 1 : ℕ) : ℤ)) - 1 : ℤ) = 1 := by norm_num
        rw [h1]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        rw [Complex.I_sq]
        ring
      have hp1_nu0 : B.form (typeDLambda1 2 hn B)
          ((typeDRootSystem 2 hn).root (typeDNu 2 hn 0 (Or.inl rfl))) =
          -Complex.I * (tpow 2 1 * (1 - Complex.I) / 2) := by
        rw [typeDNu_root_eq_sum]
        have hIcc : Finset.Icc (⟨2 - 1 - 0, by omega⟩ : Fin (2 * 2)) ⟨2 - 1, by omega⟩ =
            {⟨1, by omega⟩} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
        rw [hIcc, Finset.sum_singleton, map_add, hp1_a2, hp1_a3]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hp2_nu0 : B.form (typeDLambda2 2 hn B)
          ((typeDRootSystem 2 hn).root (typeDNu 2 hn 0 (Or.inl rfl))) = -tpow 2 1 := by
        rw [typeDNu_root_eq_sum]
        have hIcc : Finset.Icc (⟨2 - 1 - 0, by omega⟩ : Fin (2 * 2)) ⟨2 - 1, by omega⟩ =
            {⟨1, by omega⟩} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
        rw [hIcc, Finset.sum_singleton, map_add,
          typeDLambda2_pairing_simple_gt 2 hn B le_rfl (by omega), add_zero,
          typeDLambda2_pairing_simple_n_sub_one 2 hn B, hp1_a2]
      let u : ℂ := a * (tpow 2 1 * (1 - Complex.I) / 2)
      let w : ℂ := b * (-tpow 2 1)
      have hu_norm : ‖u‖ = c := by
        have h := hpair (typeDSimpleIdx 2 hn ⟨2, by omega⟩)
        rw [typeDLambda2_pairing_simple_gt 2 hn B le_rfl (by omega),
          mul_zero, add_zero, hp1_a3] at h
        exact h
      have hw_norm : ‖w‖ = c := by
        have h := hpair (typeDBeta 2 hn)
        have h1 : B.form (typeDLambda1 2 hn B) ((typeDRootSystem 2 hn).root (typeDBeta 2 hn)) =
            0 := by
          rw [← typeDCarterIdx_n 2 hn, typeDLambda1_pairing_carter, typeDV1_n 2 hn, mul_zero]
        rw [h1, mul_zero, zero_add, hp2_beta] at h
        exact h
      have heta_norm : ‖w - u‖ = c := by
        have h := hpair (typeDEta 2 hn 1 (by omega) (by omega))
        rw [hp1_eta, hp2_eta] at h
        have hid : a * (-Complex.I * (tpow 2 1 * (1 - Complex.I) / 2)) +
            b * (Complex.I * (-tpow 2 1)) = Complex.I * (w - u) := by
          dsimp [u, w]; ring
        rw [hid, Complex.norm_mul, Complex.norm_I, one_mul] at h
        exact h
      have hnu0_norm : ‖w - Complex.I * u‖ = c := by
        have h := hpair (typeDNu 2 hn 0 (Or.inl rfl))
        rw [hp1_nu0, hp2_nu0] at h
        have hid : a * (-Complex.I * (tpow 2 1 * (1 - Complex.I) / 2)) + b * (-tpow 2 1) =
            w - Complex.I * u := by
          dsimp [u, w]; ring
        rwa [hid] at h
      have hu2 : u.re ^ 2 + u.im ^ 2 = c ^ 2 := by
        have h := congrArg (fun x : ℝ ↦ x ^ 2) hu_norm
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        linarith
      have hw2 : w.re ^ 2 + w.im ^ 2 = c ^ 2 := by
        have h := congrArg (fun x : ℝ ↦ x ^ 2) hw_norm
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        linarith
      have heta2 : (w - u).re ^ 2 + (w - u).im ^ 2 = c ^ 2 := by
        have h := congrArg (fun x : ℝ ↦ x ^ 2) heta_norm
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        linarith
      have hnu2 : (w - Complex.I * u).re ^ 2 + (w - Complex.I * u).im ^ 2 = c ^ 2 := by
        have h := congrArg (fun x : ℝ ↦ x ^ 2) hnu0_norm
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        linarith
      simp only [Complex.sub_re, Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im] at heta2 hnu2
      have hd1 : 2 * (w.re * u.re + w.im * u.im) = c ^ 2 := by nlinarith
      have hd2 : 2 * (w.im * u.re - w.re * u.im) = c ^ 2 := by nlinarith
      have hlag : 4 * (w.re ^ 2 + w.im ^ 2) * (u.re ^ 2 + u.im ^ 2) =
          (2 * (w.re * u.re + w.im * u.im)) ^ 2 + (2 * (w.im * u.re - w.re * u.im)) ^ 2 := by
        ring
      rw [hw2, hu2, hd1, hd2] at hlag
      have hc4_zero : (c ^ 2) * (c ^ 2) = 0 := by
        linarith [show 4 * c ^ 2 * c ^ 2 = 4 * (c ^ 2 * c ^ 2) by ring]
      have hc0 : c = 0 := mul_self_eq_zero.mp (by rw [← sq]; exact mul_self_eq_zero.mp hc4_zero)
      have hw0 : w = 0 := by
        rw [hc0] at hw_norm
        exact norm_eq_zero.mp hw_norm
      have hu0 : u = 0 := by
        rw [hc0] at hu_norm
        exact norm_eq_zero.mp hu_norm
      have hb0 : b = 0 := by
        have hne : (-tpow 2 1 : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
        exact (mul_eq_zero.mp hw0).resolve_right hne
      have ha0 : a = 0 := by
        have hne1 : tpow 2 1 ≠ 0 := Complex.exp_ne_zero _
        have hne2 : (1 - Complex.I : ℂ) ≠ 0 := by
          intro h
          have := congrArg Complex.re h
          norm_num at this
        have hne : tpow 2 1 * (1 - Complex.I) / 2 ≠ 0 :=
          div_ne_zero (mul_ne_zero hne1 hne2) two_ne_zero
        exact (mul_eq_zero.mp hu0).resolve_right hne
      exact ⟨ha0, hb0, hc0⟩
  rcases hab_zero with ⟨ha0, hb0, hc0⟩
  refine ⟨hc0, ?_⟩
  rw [hx₀_eq, hx₀_lin, ha0, hb0, zero_smul, zero_smul, add_zero, smul_zero]

/-- No `e^{i\pi / n}`-eigenvector of any conjugate `\sigma' = \mu \sigma \mu^{-1}` in `D_{2n}`
has intrinsic quotient Weyl-orbit spectrum equal to `Multiset.replicate (4 * n - 2) 1`
(`JPA-Toda-mathematics-revised.tex:87,560-576`). -/
theorem typeD_no_unit_orbitSpectrum (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (μ : (typeDRootSystem n hn).weylGroup)
    {lam : Fin (DynkinType.D (2 * n)).rank → ℂ}
    (hlam : (typeDRootSystem n hn).weylGroupRootRep (μ * typeDSigma n hn * μ⁻¹) lam =
      Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) • lam) :
    weylOrbitQuotientSpectrum B (μ * typeDSigma n hn * μ⁻¹)
        (Complex.norm_exp_ofReal_mul_I (Real.pi / n)) hlam ≠
      Multiset.replicate (4 * n - 2) 1 := by
  classical
  intro heq
  have h1 : ∀ r : Fin (DynkinType.D (2 * n)).numRoots, weylOrbitValue B lam r = 1 := by
    intro r
    have hval_mem := weylOrbitValue_mem_weylOrbitQuotientSpectrum B (μ * typeDSigma n hn * μ⁻¹)
      (Complex.norm_exp_ofReal_mul_I (Real.pi / n)) hlam r
    rw [heq, Multiset.mem_replicate] at hval_mem
    exact hval_mem.2
  have hc0 := (typeD_no_constant_orbitValue n hn B μ
    (Module.End.mem_eigenspace_iff.mpr hlam) h1).1
  norm_num at hc0

end TypeDLambda2Erratum

end Papers.arxiv_2606_23887
