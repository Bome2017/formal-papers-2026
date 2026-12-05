module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06016.PlanarWeakSpectrum
public import Papers.arxiv_2603_06016.SubspaceLift

/-!
# Spectrum Theorems 1 and 2

Assembles the main results of Oleg N. German's *On the spectrum of Diophantine exponents of
lattices* (`arXiv:2603.06016v1`) in all dimensions $d \ge 2$:

* **Theorem 1** (`regularExponentSpectrum_eq_Ici`): for every integer $d \ge 2$, the regular
  Diophantine exponent spectrum $\boldsymbol{\Omega}_d = \{ \omega(\Lambda) \mid \Lambda \subseteq
  \mathbb{R}^d \text{ full-rank lattice} \}$ equals $[0, +\infty]$.
* **Theorem 2** (`weakUniformExponentSpectrum_eq_Ici`): for every integer $d \ge 2$, the weak
  uniform Diophantine exponent spectrum $\bar{\boldsymbol{\Omega}}_d = \{ \bar\omega(\Lambda) \mid
  \Lambda \subseteq \mathbb{R}^d \text{ full-rank lattice} \}$ equals $[0, +\infty]$.

The $d = 2$ case comes from `PlanarConstructions.lean` and `PlanarWeakSpectrum.lean` (Section 7).
For $d = n + 2 \ge 3$, we choose $0 < a_i, b_i < 1/2$ with distinct ratios $a_i / b_i$, apply
`PlanarConstructions` / `PlanarWeakSpectrum` (for $\Gamma_0$ with the prescribed $\omega$ or
hyperbolic-minima asymptotics), rotate $\Gamma = D_\tau \Gamma_0$ using Lemma 3
(`exists_tau_isLogBadlyApproximable_hyperbolicShiftLattice`) so $\mathbf{L}$ is logarithmically
badly approximable with respect to $\Gamma$, apply Lemma 1 (`formsDiophantineExponent_eq_max`) or
Lemma 2 (`formsWeakUniformExponent_eq`), embed via Lemma 4 and the Section 6 metric lemma
(`exists_mem_unitProductCube_coordGeomMean_gt`), and conclude via Lemma 5
(`diophantineExponent_complementLattice_eq_max`, `weakUniformExponent_complementLattice_eq_max`),
under standard Lean axioms.

## Source correspondence

* Section 1, Theorems 1 and 2, lines 206--219, and Section 7, lines 1064--1156 of Oleg N.
  German, `arXiv:2603.06016v1`.
-/

@[expose] public section

namespace Papers.arxiv_2603_06016

private theorem exists_params_half {n : ℕ} :
    ∃ a b : Fin n → ℝ,
      (∀ i, 0 < a i ∧ a i < 1 / 2) ∧
      (∀ i, 0 < b i ∧ b i < 1 / 2) ∧
      Function.Injective (fun i ↦ a i / b i) := by
  refine ⟨fun i ↦ 1 / ((i.val : ℝ) + 3), fun _ ↦ 1 / 4, ?_, ?_, ?_⟩
  · intro i
    have hi : (3 : ℝ) ≤ (i.val : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
    exact ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  · intro _; norm_num
  · intro i j hij
    have heq : (4 : ℝ) / ((i.val : ℝ) + 3) = (4 : ℝ) / ((j.val : ℝ) + 3) := by
      simpa [div_eq_mul_inv] using hij
    have hdenom : (i.val : ℝ) + 3 = (j.val : ℝ) + 3 := by
      have hi : (0 : ℝ) < (i.val : ℝ) + 3 := by positivity
      have hj : (0 : ℝ) < (j.val : ℝ) + 3 := by positivity
      field_simp [hi.ne', hj.ne'] at heq
      linarith
    have hval : i.val = j.val := by
      have : (i.val : ℝ) = (j.val : ℝ) := by linarith
      exact_mod_cast this
    exact Fin.ext hval

/-- Every value $\alpha \in [0, +\infty]$ is realized as the regular Diophantine exponent
$\omega(\Lambda)$ of a full-rank lattice $\Lambda \subseteq \mathbb{R}^d$ for $d = n + 2 \ge 3$. -/
private theorem exists_lattice_diophantineExponent_eq_higher (n : ℕ) (hn : 1 ≤ n)
    (α : EReal) (hα : 0 ≤ α) :
    ∃ (Λ : Submodule ℤ (Fin (n + 2) → ℝ)) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
      diophantineExponent Λ = α := by
  induction α using EReal.rec with
  | bot => exfalso; exact not_le_of_gt (EReal.bot_lt_coe 0) hα
  | top =>
    exact ⟨stdIntLattice (n + 2), inferInstance, inferInstance,
      diophantineExponent_stdIntLattice (by omega)⟩
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.mp hα
    obtain ⟨a, b, ha, hb, hinj⟩ := exists_params_half (n := n)
    let L := liftForms a b
    have ha_pos : ∀ i, 0 < a i := fun i ↦ (ha i).1
    have hb_pos : ∀ i, 0 < b i := fun i ↦ (hb i).1
    have hb_ne : ∀ i, b i ≠ 0 := fun i ↦ (hb_pos i).ne'
    have hcoeffs : HasNonzeroCoeffs L := hasNonzeroCoeffs_liftForms ha_pos hb_pos
    have hnonprop : PairwiseNonProportional L := pairwiseNonProportional_liftForms hb_ne hinj
    let δ : ℝ := ((n : ℝ) + 2) * r / 2 + (n : ℝ) / 2
    have hδ : 0 ≤ δ := by positivity
    let Γ₀ := planarLattice (regularCFReal (2 * δ)) (regularCFReal (2 * δ))
    have hωΓ₀ : diophantineExponent Γ₀ = (δ : EReal) := by
      rw [diophantineExponent_planarLattice_regularCFReal (by positivity)]
      congr 1; ring
    obtain ⟨τ, hlogbad⟩ := exists_tau_isLogBadlyApproximable_hyperbolicShiftLattice Γ₀ L hcoeffs
    let Γ := hyperbolicShiftLattice τ Γ₀
    have hdiscΓ : DiscreteTopology Γ := hyperbolicShiftLattice_discreteTopology τ Γ₀
    have hlatΓ : IsZLattice ℝ Γ := hyperbolicShiftLattice_isZLattice τ Γ₀
    have hωΓ : diophantineExponent Γ = (δ : EReal) := by
      rwa [diophantineExponent_hyperbolicShiftLattice]
    have hωL : formsDiophantineExponent L Γ = (r : EReal) := by
      rw [formsDiophantineExponent_eq_max hn Γ L hcoeffs hnonprop hlogbad hωΓ]
      congr 1
      have hcalc : (2 * δ - (n : ℝ)) / ((n : ℝ) + 2) = r := by
        dsimp [δ]; field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]; ring
      rw [hcalc, max_eq_right hr]
    obtain ⟨v₁, v₂, hv₁_pos, hv₂_pos, hlindep_pair, hspan_L⟩ :=
      exists_pos_basis_liftedLattice ha_pos hb_pos Γ
    obtain ⟨box_b, _, hbox_lindep⟩ :=
      exists_unitProductCube_linearIndependent hn hv₁_pos hlindep_pair
    obtain ⟨E, hE_mem, c, hc_pos, hbad_E⟩ :=
      exists_mem_unitProductCube_coordGeomMean_gt (by omega : 3 ≤ n + 2)
        v₁ v₂ hv₁_pos hv₂_pos box_b hbox_lindep (ε := 1) zero_lt_one
    have hlindep_E := hbox_lindep E hE_mem
    let _ := discreteTopology_complementLattice (by omega : 3 ≤ n + 2) hlindep_E
    have hlat_E := isZLattice_complementLattice (by omega : 3 ≤ n + 2) hlindep_E
    refine ⟨complementLattice v₁ v₂ E, inferInstance, hlat_E, ?_⟩
    rw [diophantineExponent_complementLattice_eq_max hn ha hb Γ hspan_L E hlindep_E
      ⟨1, c, zero_lt_one, hc_pos, hbad_E⟩, hωL, max_eq_right hα]

/-- Every value $\alpha \in [0, +\infty]$ is realized as the weak uniform Diophantine
exponent $\bar\omega(\Lambda)$ of a full-rank lattice $\Lambda \subseteq \mathbb{R}^d$ for
$d = n + 2 \ge 3$. -/
private theorem exists_lattice_weakUniformExponent_eq_higher (n : ℕ) (hn : 1 ≤ n)
    (α : EReal) (hα : 0 ≤ α) :
    ∃ (Λ : Submodule ℤ (Fin (n + 2) → ℝ)) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
      weakUniformExponent Λ = α := by
  induction α using EReal.rec with
  | bot => exfalso; exact not_le_of_gt (EReal.bot_lt_coe 0) hα
  | top =>
    exact ⟨stdIntLattice (n + 2), inferInstance, inferInstance,
      weakUniformExponent_stdIntLattice (by omega)⟩
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.mp hα
    obtain ⟨a, b, ha, hb, hinj⟩ := exists_params_half (n := n)
    let L := liftForms a b
    have ha_pos : ∀ i, 0 < a i := fun i ↦ (ha i).1
    have hb_pos : ∀ i, 0 < b i := fun i ↦ (hb i).1
    have hb_ne : ∀ i, b i ≠ 0 := fun i ↦ (hb_pos i).ne'
    have hcoeffs : HasNonzeroCoeffs L := hasNonzeroCoeffs_liftForms ha_pos hb_pos
    have hnonprop : PairwiseNonProportional L := pairwiseNonProportional_liftForms hb_ne hinj
    -- Solve `β^2 - (((n : ℝ) + 2) * r) * β - ((n : ℝ) + 1) = 0` with `β > 1`:
    let s : ℝ := ((n : ℝ) + 2) * r
    let β : ℝ := (s + Real.sqrt (s ^ 2 + 4 * ((n : ℝ) + 1))) / 2
    have h_disc : 4 * ((n : ℝ) + 1) ≥ 8 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h_sqrt_gt2 : 2 < Real.sqrt (s ^ 2 + 4 * ((n : ℝ) + 1)) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith [sq_nonneg s]
    have hβ_gt1 : 1 < β := by
      have hs : 0 ≤ s := by positivity
      dsimp [β]; linarith
    have h_quad : β ^ 2 - s * β - ((n : ℝ) + 1) = 0 := by
      have hsq : Real.sqrt (s ^ 2 + 4 * ((n : ℝ) + 1)) ^ 2 = s ^ 2 + 4 * ((n : ℝ) + 1) :=
        Real.sq_sqrt (by positivity)
      dsimp [β]; nlinarith
    have hβ_ge_sqrt : Real.sqrt ((n : ℝ) + 1) ≤ β := by
      have hs : 0 ≤ s := by positivity
      have hβ_nn : 0 ≤ β := (zero_lt_one.trans hβ_gt1).le
      exact Real.sqrt_le_iff.mpr ⟨hβ_nn, by nlinarith⟩
    have h_target_eq : (β - ((n : ℝ) + 1) * β⁻¹) / ((n : ℝ) + 2) = r := by
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ_gt1).ne'
      have h1 : β - ((n : ℝ) + 1) * β⁻¹ = s := by
        field_simp [hβ0]; linarith
      rw [h1]; dsimp [s]; field_simp [hn2]
    let θ₀ := weakCFTheta β
    let η₀ := weakCFEta β
    have hdet₀ : θ₀ * η₀ + 1 ≠ 0 := by
      have hθ1 := one_lt_weakCFTheta hβ_gt1
      have hη1 := one_lt_weakCFEta hβ_gt1
      nlinarith
    let _ := planarLattice_discreteTopology hdet₀
    have hlat₀ : IsZLattice ℝ (planarLattice θ₀ η₀) := planarLattice_isZLattice hdet₀
    obtain ⟨x₀, hx₀, hnorm₀, hprod₀⟩ :=
      exists_successiveHyperbolicMinima_planarLattice_weakCF hβ_gt1
    obtain ⟨τ, hlogbad⟩ :=
      exists_tau_isLogBadlyApproximable_hyperbolicShiftLattice (planarLattice θ₀ η₀) L hcoeffs
    let Γ := hyperbolicShiftLattice τ (planarLattice θ₀ η₀)
    have hdiscΓ : DiscreteTopology Γ :=
      hyperbolicShiftLattice_discreteTopology τ (planarLattice θ₀ η₀)
    have hlatΓ : IsZLattice ℝ Γ := hyperbolicShiftLattice_isZLattice τ (planarLattice θ₀ η₀)
    let T := hyperbolicDiag τ
    let N : Seminorm ℝ (Fin 2 → ℝ) := (normSeminorm ℝ (Fin 2 → ℝ)).comp T.symm.toLinearMap
    have hN : ∀ v, N v = 0 → v = 0 := fun v hv ↦ T.symm.injective (by
      rw [map_zero]
      exact norm_eq_zero.mp (show ‖T.symm v‖ = 0 from hv))
    have hNT : ∀ w, N (T w) = ‖w‖ := fun w ↦ by
      change ‖T.symm (T w)‖ = ‖w‖
      rw [T.symm_apply_apply]
    have hx_min : IsSuccessiveHyperbolicMinimaSeq N Γ (fun k ↦ T (x₀ k)) := by
      have hmap := hx₀.map_linearEquiv T (coordGeomMean_hyperbolicDiag τ)
      simpa [Γ, hyperbolicShiftLattice_def] using hmap
    have hnorm_N : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
        a₁ * (N (T (x₀ k))) ^ β ≤ N (T (x₀ (k + 1))) ∧
          N (T (x₀ (k + 1))) ≤ a₂ * (N (T (x₀ k))) ^ β := by
      simpa only [hNT] using hnorm₀
    have hprod_N : ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
        b₁ * (N (T (x₀ k))) ^ ((1 - β ^ 2) / 2) ≤ coordGeomMean (T (x₀ k)) ∧
          coordGeomMean (T (x₀ k)) ≤ b₂ * (N (T (x₀ k))) ^ ((1 - β ^ 2) / 2) := by
      have hmeanT : ∀ w, coordGeomMean (T w) = coordGeomMean w := coordGeomMean_hyperbolicDiag τ
      simpa only [hNT, hmeanT] using hprod₀
    have hωL : formsWeakUniformExponent L Γ = (r : EReal) := by
      have heq := formsWeakUniformExponent_eq hn Γ L hcoeffs hnonprop hlogbad
        hN hx_min hβ_ge_sqrt hnorm_N hprod_N
      rw [heq, h_target_eq]
    obtain ⟨v₁, v₂, hv₁_pos, hv₂_pos, hlindep_pair, hspan_L⟩ :=
      exists_pos_basis_liftedLattice ha_pos hb_pos Γ
    obtain ⟨box_b, _, hbox_lindep⟩ :=
      exists_unitProductCube_linearIndependent hn hv₁_pos hlindep_pair
    obtain ⟨E, hE_mem, c, hc_pos, hbad_E⟩ :=
      exists_mem_unitProductCube_coordGeomMean_gt (by omega : 3 ≤ n + 2)
        v₁ v₂ hv₁_pos hv₂_pos box_b hbox_lindep (ε := 1) zero_lt_one
    have hlindep_E := hbox_lindep E hE_mem
    let _ := discreteTopology_complementLattice (by omega : 3 ≤ n + 2) hlindep_E
    have hlat_E := isZLattice_complementLattice (by omega : 3 ≤ n + 2) hlindep_E
    refine ⟨complementLattice v₁ v₂ E, inferInstance, hlat_E, ?_⟩
    rw [weakUniformExponent_complementLattice_eq_max hn ha hb Γ hspan_L E hlindep_E
      ⟨1, c, zero_lt_one, hc_pos, hbad_E⟩, hωL, max_eq_right hα]

/-- **Theorem 1**: For every dimension $d \ge 2$,
the spectrum $\boldsymbol{\Omega}_d = \{\omega(\Lambda) \mid \Lambda \subseteq \mathbb{R}^d
\text{ full-rank lattice}\}$ equals $[0, +\infty]$. -/
theorem regularExponentSpectrum_eq_Ici {d : ℕ} (hd : 2 ≤ d) :
    regularExponentSpectrum d = Set.Ici (0 : EReal) := by
  refine Set.Subset.antisymm (regularExponentSpectrum_subset_Ici (by omega)) fun α hα ↦ ?_
  rcases eq_or_lt_of_le hd with rfl | hd3
  · exact regularExponentSpectrum_two ▸ hα
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 2 := ⟨d - 2, by omega⟩
    obtain ⟨Λ, hdisc, hlat, hω⟩ :=
      exists_lattice_diophantineExponent_eq_higher n (by omega) α hα
    exact ⟨Λ, hdisc, hlat, hω⟩

/-- **Theorem 2**: For every dimension $d \ge 2$,
the weak uniform spectrum $\bar{\boldsymbol{\Omega}}_d = \{\bar\omega(\Lambda) \mid \Lambda
\subseteq \mathbb{R}^d \text{ full-rank lattice}\}$ equals $[0, +\infty]$. -/
theorem weakUniformExponentSpectrum_eq_Ici {d : ℕ} (hd : 2 ≤ d) :
    weakUniformExponentSpectrum d = Set.Ici (0 : EReal) := by
  refine Set.Subset.antisymm (weakUniformExponentSpectrum_subset_Ici (by omega)) fun α hα ↦ ?_
  rcases eq_or_lt_of_le hd with rfl | hd3
  · exact weakUniformExponentSpectrum_two ▸ hα
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 2 := ⟨d - 2, by omega⟩
    obtain ⟨Λ, hdisc, hlat, hω⟩ :=
      exists_lattice_weakUniformExponent_eq_higher n (by omega) α hα
    exact ⟨Λ, hdisc, hlat, hω⟩

end Papers.arxiv_2603_06016

