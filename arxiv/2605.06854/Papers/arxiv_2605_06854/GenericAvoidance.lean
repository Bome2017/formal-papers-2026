module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06854.Varieties
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generic Mixed-Term Avoidance on Products of Non-Degenerate Conic Varieties

Complete proof under standard Lean axioms of the generic mixed-term avoidance theorem of Johnston,
Lovitz, and Vijayaraghavan (FOCS 2023) in the form stated and used by Kang and Yang
(`arXiv:2605.06854v1`, Section 4).

## Main declarations

- `Papers.«arxiv-2605.06854».subspaceCodim`, `Papers.«arxiv-2605.06854».pureDiagonalIndices`,
  `Papers.«arxiv-2605.06854».image_symmTupleProd_compl_pureDiagonalIndices_two`: subspace
  codimension and pure diagonal multi-indices $\Delta_s \subseteq \mathbb{N}_\kappa^r$.
- `Papers.«arxiv-2605.06854».isOpen_zariski_le_finrank_range`,
  `Papers.«arxiv-2605.06854».isOpen_zariski_restrictedRank_gt`,
  `Papers.«arxiv-2605.06854».holdsGenericallyOn_restrictedRank_gt`: Zariski openness of maximal and
  restricted linear-map ranks along polynomial families.
- `Papers.«arxiv-2605.06854».generic_mixed_term_avoidance`,
  `Papers.«arxiv-2605.06854».generic_mixed_term_avoidance_of_finrank_eq`,
  `Papers.«arxiv-2605.06854».generic_symmSquareProd_avoidance`,
  `Papers.«arxiv-2605.06854».generic_symmRankOne_pair_avoidance`: generic mixed-term avoidance on
  products of non-degenerate conic varieties and symmetric-square / rank-one specializations.

## Source correspondence

- `sections/simplex.tex` (`\label{thm:sim:calK-dim}`,
  `\eqref{eq:sim:calK-dim}`, `\eqref{eq:sim:linspace-variety-intersection}`,
  `\eqref{eq:sim:minface-proof-dimK}`, `\eqref{eq:sim:minface-proof-intersection}`).

-/
@[expose] public section
namespace Papers.arxiv_2605_06854
open Set
/-! ### Subspace codimension and pure diagonal multi-indices -/
section SubspaceCodimAndDiagonal
/-- Codimension $\mathrm{codim}(\mathcal{K}) = \dim_{\mathbb{R}}(\mathcal{W} / \mathcal{K})$ of a
linear subspace $\mathcal{K} \subseteq \mathcal{W}$ of an $\mathbb{R}$-vector space. -/
noncomputable def subspaceCodim {W : Type*} [AddCommGroup W] [Module ℝ W]
    (K : Submodule ℝ W) : ℕ := Module.finrank ℝ (W ⧸ K)
/-- Definitional formula for `subspaceCodim`. -/
theorem subspaceCodim_def {W : Type*} [AddCommGroup W] [Module ℝ W]
    (K : Submodule ℝ W) : subspaceCodim K = Module.finrank ℝ (W ⧸ K) := rfl
section FiniteDimW
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
/-- Rank-codimension identity $\mathrm{codim}(\mathcal{K}) + \dim \mathcal{K} =
\dim \mathcal{W}$. -/
theorem subspaceCodim_add_finrank (K : Submodule ℝ W) :
    subspaceCodim K + Module.finrank ℝ K = Module.finrank ℝ W := by
  rw [subspaceCodim_def]; exact Submodule.finrank_quotient_add_finrank K
/-- Subtraction formula $\mathrm{codim}(\mathcal{K}) = \dim \mathcal{W} - \dim \mathcal{K}$. -/
theorem subspaceCodim_eq_finrank_sub (K : Submodule ℝ W) :
    subspaceCodim K = Module.finrank ℝ W - Module.finrank ℝ K := by
  have h := subspaceCodim_add_finrank K; omega
end FiniteDimW
@[simp] theorem subspaceCodim_bot (W : Type*) [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] : subspaceCodim (⊥ : Submodule ℝ W) = Module.finrank ℝ W := by
  rw [subspaceCodim_eq_finrank_sub, finrank_bot, Nat.sub_zero]
@[simp] theorem subspaceCodim_top (W : Type*) [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] : subspaceCodim (⊤ : Submodule ℝ W) = 0 := by
  rw [subspaceCodim_eq_finrank_sub, finrank_top, Nat.sub_self]
/-- Dimension of $\mathrm{Dual}_{\mathbb{R}}(\mathcal{W} / \mathcal{K})$ equals
`subspaceCodim K`. -/
theorem finrank_dual_quotient_eq_subspaceCodim {W : Type*} [AddCommGroup W] [Module ℝ W]
    (K : Submodule ℝ W) :
    Module.finrank ℝ (Module.Dual ℝ (W ⧸ K)) = subspaceCodim K := by
  rw [Subspace.dual_finrank_eq, subspaceCodim_def]
/-- Pure diagonal multi-index locus $\Delta_s = \{\kappa e_i \mid i < s\} \subseteq
\mathbb{N}_\kappa^r$. -/
def pureDiagonalIndices (r κ s : ℕ) : Set (HomogeneousIndex r κ) :=
  {α | ∃ i : Fin r, i.1 < s ∧ α.1 = Pi.single i κ}
/-- Definitional formula for `pureDiagonalIndices`. -/
theorem pureDiagonalIndices_def (r κ s : ℕ) :
    pureDiagonalIndices r κ s = {α | ∃ i : Fin r, i.1 < s ∧ α.1 = Pi.single i κ} := rfl
@[simp, grind =] theorem mem_pureDiagonalIndices_iff {r κ s : ℕ} {α : HomogeneousIndex r κ} :
    α ∈ pureDiagonalIndices r κ s ↔ ∃ i : Fin r, i.1 < s ∧ α.1 = Pi.single i κ := Iff.rfl
@[simp] theorem pureDiagonalIndices_zero (r κ : ℕ) : pureDiagonalIndices r κ 0 = ∅ := by ext α; simp
private lemma exists_mem_ge_one_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : 1 ≤ ∑ i ∈ s, f i) : ∃ i ∈ s, 1 ≤ f i := by
  by_contra! hall
  have h0 : ∑ i ∈ s, f i = 0 := Finset.sum_eq_zero fun i hi ↦ Nat.lt_one_iff.mp (hall i hi); omega
private lemma eq_of_le_of_sum_eq {r : ℕ} {f g : Fin r → ℕ} (hle : ∀ k, f k ≤ g k)
    (hsum : ∑ k, f k = ∑ k, g k) : f = g :=
  funext fun k ↦ (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hsum k (Finset.mem_univ k)
private lemma eq_single_two_or_exists_lt_pair {r : ℕ} (α : HomogeneousIndex r 2) :
    (∃ i : Fin r, α.1 = Pi.single i 2) ∨
      ∃ i j : Fin r, i < j ∧ α.1 = Pi.single i 1 + Pi.single j 1 := by
  have hsum : ∑ k : Fin r, α.1 k = 2 := α.2
  obtain ⟨i, _, hi_ge⟩ := exists_mem_ge_one_of_sum_pos (by omega : 1 ≤ ∑ k : Fin r, α.1 k)
  have hi_le : α.1 i ≤ 2 := by
    have := Finset.single_le_sum (f := α.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  rcases eq_or_lt_of_le hi_le with hi2 | hi_lt2
  · refine Or.inl ⟨i, (eq_of_le_of_sum_eq (fun k ↦ ?_) (by simp [hsum])).symm⟩
    by_cases hki : k = i <;> [subst hki; skip] <;> simp [Pi.single_eq_of_ne, *]
  · right; have hi1 : α.1 i = 1 := by omega
    have hrest : ∑ k ∈ Finset.univ.erase i, α.1 k = 1 := by
      have := Finset.add_sum_erase Finset.univ α.1 (Finset.mem_univ i); omega
    obtain ⟨j, hj_er, hj_ge⟩ := exists_mem_ge_one_of_sum_pos hrest.ge
    have hji : j ≠ i := Finset.ne_of_mem_erase hj_er
    have heq : α.1 = Pi.single i 1 + Pi.single j 1 := (eq_of_le_of_sum_eq (fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [hi1, Pi.single_eq_of_ne hji.symm]
      · by_cases hkj : k = j
        · subst hkj; simpa [Pi.single_eq_of_ne hji] using hj_ge
        · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj])
      (by simp [Finset.sum_add_distrib, hsum])).symm
    rcases lt_trichotomy i j with hij | rfl | hji_lt
    · exact ⟨i, j, hij, heq⟩
    · exact False.elim (hji rfl)
    · exact ⟨j, i, hji_lt, by rw [heq, add_comm]⟩
/-- At $\kappa = 2$ and $s = r$, the mixed symmetric tuple products indexed by
$\mathbb{N}_2^r \setminus \Delta_r$ coincide with $\{v_i \vee v_j \mid i < j\}$. -/
theorem image_symmTupleProd_compl_pureDiagonalIndices_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r : ℕ} (v : Fin r → V) : symmTupleProd v '' (pureDiagonalIndices r 2 r)ᶜ =
      {z : SymmTensor V 2 | ∃ i j : Fin r, i < j ∧ z = symmSquareProd (v i) (v j)} := by
  ext z; constructor
  · rintro ⟨α, hα, rfl⟩
    rcases eq_single_two_or_exists_lt_pair α with ⟨i, hi⟩ | ⟨i, j, hij, hij_eq⟩
    · exact False.elim (hα ⟨i, i.2, hi⟩)
    · rw [show α = ⟨Pi.single i 1 + Pi.single j 1, by simp [Finset.sum_add_distrib]⟩ from
        HomogeneousIndex.ext hij_eq]; exact ⟨i, j, hij, symmTupleProd_pair v i j⟩
  · rintro ⟨i, j, hij, rfl⟩
    let α : HomogeneousIndex r 2 :=
      ⟨Pi.single i 1 + Pi.single j 1, by simp [Finset.sum_add_distrib]⟩
    refine ⟨α, fun ⟨k, _, hk⟩ ↦ ?_, symmTupleProd_pair v i j⟩; have hval := congrFun hk i
    simp only [α, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.ne] at hval
    by_cases hik : i = k <;> [subst hik; skip] <;> simp [Pi.single_eq_of_ne, *] at hval
end SubspaceCodimAndDiagonal
/-! ### Zariski openness of polynomial-matrix rank and generic restricted rank -/
section ZariskiRankOpenness
variable {U W Y Y₁ Y₂ : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
  [AddCommGroup Y₁] [Module ℝ Y₁] [FiniteDimensional ℝ Y₁]
  [AddCommGroup Y₂] [Module ℝ Y₂] [FiniteDimensional ℝ Y₂]
private lemma IsIrreducibleVariety.isIrreducible {Z : Set U} (hZ : IsIrreducibleVariety Z) :
    @IsIrreducible U (Module.zariskiTopology ℝ U) Z := (isIrreducibleVariety_iff.mp hZ).2
private lemma IsNonDegenerateConicVariety.isIrreducibleVariety {d : ℕ} {X : Set U}
    (hX : IsNonDegenerateConicVariety d X) : IsIrreducibleVariety X :=
  (Eq.mp (isNonDegenerateConicVariety_def d X) hX).1
private lemma HoldsGenericallyOn.exists_mem_inter_open {Z O : Set U} (hZ : IsIrreducibleVariety Z)
    {P : U → Prop} (hP : HoldsGenericallyOn Z P)
    (hO : @IsOpen U (Module.zariskiTopology ℝ U) O) (hne : (Z ∩ O).Nonempty) :
    ∃ u₀ ∈ Z ∩ O, P u₀ := by
  let _ : TopologicalSpace U := Module.zariskiTopology ℝ U
  obtain ⟨O₁, hO₁, hd₁, hP₁⟩ := holdsGenericallyOn_iff.mp hP
  have _ : Nonempty Z := hZ.isIrreducible.1.to_subtype
  obtain ⟨⟨z, hz⟩, hz₁⟩ := hd₁.nonempty
  obtain ⟨u₀, hu₀Z, hu₀₁, hu₀O⟩ := hZ.isIrreducible.2 O₁ O hO₁ hO ⟨z, hz, hz₁⟩ hne
  exact ⟨u₀, ⟨hu₀Z, hu₀O⟩, hP₁ u₀ ⟨hu₀Z, hu₀₁⟩⟩
omit [FiniteDimensional ℝ Y₁] [FiniteDimensional ℝ Y₂] in
/-- Restricted-rank identity: for linear maps $\psi : W \to Y_1$ and $\theta : W \to Y_2$ on a
finite-dimensional $\mathbb{R}$-vector space $W$,
$\mathrm{rank}(\theta|_{\ker \psi}) + \mathrm{rank}(\psi) = \mathrm{rank}(\psi, \theta)$. -/
theorem finrank_range_comp_ker_subtype_add (ψ : W →ₗ[ℝ] Y₁) (θ : W →ₗ[ℝ] Y₂) :
    Module.finrank ℝ (LinearMap.range (θ.comp (LinearMap.ker ψ).subtype)) +
      Module.finrank ℝ (LinearMap.range ψ) = Module.finrank ℝ (LinearMap.range (ψ.prod θ)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 := LinearMap.finrank_range_add_finrank_ker (θ.comp (LinearMap.ker ψ).subtype)
  have h3 := LinearMap.finrank_range_add_finrank_ker (ψ.prod θ)
  have hmap : Submodule.map (LinearMap.ker ψ).subtype
      (LinearMap.ker (θ.comp (LinearMap.ker ψ).subtype)) = LinearMap.ker (ψ.prod θ) := by
    ext w; constructor
    · rintro ⟨⟨a, ha⟩, hθa, rfl⟩; exact LinearMap.mem_ker.mpr (Prod.ext ha hθa)
    · intro hw; have hp := Prod.ext_iff.mp (LinearMap.mem_ker.mp hw); exact ⟨⟨w, hp.1⟩, hp.2, rfl⟩
  have hker : Module.finrank ℝ (LinearMap.ker (θ.comp (LinearMap.ker ψ).subtype)) =
      Module.finrank ℝ (LinearMap.ker (ψ.prod θ)) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega
omit [FiniteDimensional ℝ Y₁] in
private lemma finrank_range_le_add_of_ker_inf (U_sub : Submodule ℝ W) (θ : W →ₗ[ℝ] Y₁)
    (α_map : W →ₗ[ℝ] Y₂) : Module.finrank ℝ (LinearMap.range (θ.comp U_sub.subtype)) ≤
      Module.finrank ℝ (LinearMap.range (θ.comp (U_sub ⊓ LinearMap.ker α_map).subtype)) +
        Module.finrank ℝ Y₂ := by
  let ψ' := α_map.comp U_sub.subtype; let θ' := θ.comp U_sub.subtype
  have hmap : Submodule.map (LinearMap.snd ℝ Y₂ Y₁) (LinearMap.range (ψ'.prod θ')) =
      LinearMap.range θ' := (LinearMap.range_comp (ψ'.prod θ') (LinearMap.snd ℝ Y₂ Y₁)).symm
  have hprod_ge : Module.finrank ℝ (LinearMap.range θ') ≤
      Module.finrank ℝ (LinearMap.range (ψ'.prod θ')) := by
    rw [← hmap]; exact Submodule.finrank_map_le _ _
  have hident := finrank_range_comp_ker_subtype_add ψ' θ'
  have hrange_eq : LinearMap.range (θ'.comp (LinearMap.ker ψ').subtype) =
      LinearMap.range (θ.comp (U_sub ⊓ LinearMap.ker α_map).subtype) := by
    ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Subtype.exists, LinearMap.mem_ker, Submodule.mem_inf, ψ', θ']
    exact ⟨fun ⟨w, hwU, hwZ, hwy⟩ ↦ ⟨w, ⟨hwU, hwZ⟩, hwy⟩,
      fun ⟨w, ⟨hwU, hwZ⟩, hwy⟩ ↦ ⟨w, hwU, hwZ, hwy⟩⟩
  have hZ := Submodule.finrank_le (LinearMap.range ψ')
  rw [hrange_eq] at hident; dsimp only [θ'] at hprod_ge hident; omega
omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Y₁] in
private lemma finrank_range_le_sum_of_iInf_ker_le {M : ℕ} (θ_big : W →ₗ[ℝ] Y₁)
    (φ : Fin M → (W →ₗ[ℝ] Y)) (hker : (⨅ m : Fin M, LinearMap.ker (φ m)) ≤ LinearMap.ker θ_big) :
    Module.finrank ℝ (LinearMap.range θ_big) ≤
      ∑ m : Fin M, Module.finrank ℝ (LinearMap.range (φ m)) := by
  let Φ : W →ₗ[ℝ] ∀ m : Fin M, LinearMap.range (φ m) := LinearMap.pi fun m ↦ (φ m).rangeRestrict
  have hkerΦ : LinearMap.ker Φ ≤ LinearMap.ker θ_big := le_trans (fun u hu ↦ by
    rw [Submodule.mem_iInf]; intro m
    exact LinearMap.mem_ker.mpr (congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hu) m))) hker
  have h1 := LinearMap.finrank_range_add_finrank_ker θ_big
  have h2 := LinearMap.finrank_range_add_finrank_ker Φ; have h3 := Submodule.finrank_mono hkerΦ
  have h4 : Module.finrank ℝ (LinearMap.range Φ) ≤
      ∑ m : Fin M, Module.finrank ℝ (LinearMap.range (φ m)) :=
    (Submodule.finrank_le (LinearMap.range Φ)).trans (by rw [Module.finrank_pi_fintype])
  omega
/-- For any polynomial family of linear maps $A : U \to (W \to_{\mathbb{R}} Y)$ between
finite-dimensional $\mathbb{R}$-vector spaces and any $m \in \mathbb{N}$, the rank locus
$\{u \in U \mid m \le \mathrm{rank}(A(u))\}$ is Zariski-open in $U$. -/
theorem isOpen_zariski_le_finrank_range {A : U → (W →ₗ[ℝ] Y)} (hA : IsPolynomialMap A) (m : ℕ) :
    @IsOpen U (Module.zariskiTopology ℝ U)
      {u : U | m ≤ Module.finrank ℝ (LinearMap.range (A u))} := by
  let _ : TopologicalSpace U := Module.zariskiTopology ℝ U
  let bU := Module.finBasis ℝ U; let bW := Module.finBasis ℝ W; let bY := Module.finBasis ℝ Y
  let q := Module.finrank ℝ Y; let p := Module.finrank ℝ W
  let eMat : Matrix (Fin q) (Fin p) ℝ ≃ₗ[ℝ] (Fin q × Fin p → ℝ) :=
    { toFun := fun M ij ↦ M ij.1 ij.2, invFun := fun g i j ↦ g (i, j)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨P, hP⟩ := (isPolynomialMap_iff_basis bU
    (Module.Basis.ofEquivFun ((LinearMap.toMatrix bW bY).trans eMat))).mp hA
  let Mpoly := Matrix.of fun (i : Fin q) (j : Fin p) ↦ P (i, j)
  have hMat (u : U) : LinearMap.toMatrix bW bY (A u) =
      Mpoly.map (MvPolynomial.eval (bU.equivFun u)) := by ext i j; exact hP u (i, j)
  have heq : {u : U | m ≤ Module.finrank ℝ (LinearMap.range (A u))} =
      ⋃ (r_emb : Fin m ↪ Fin (Module.finrank ℝ Y)) (c_emb : Fin m ↪ Fin (Module.finrank ℝ W)),
        {u : U | MvPolynomial.eval (bU.equivFun u) ((Mpoly.submatrix r_emb c_emb).det) ≠ 0} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← LinearMap.rank_toMatrix (A u) bW bY,
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero, hMat u]
    refine exists_congr fun r_emb ↦ exists_congr fun c_emb ↦ ?_
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [heq]; exact isOpen_iUnion fun r_emb ↦ isOpen_iUnion fun c_emb ↦
    Module.isOpen_zariski_principal bU (Mpoly.submatrix r_emb c_emb).det
private lemma isPolynomialMap_linearMap_prod {Ψ : U → (W →ₗ[ℝ] Y₁)} {Θ : U → (W →ₗ[ℝ] Y₂)}
    (hΨ : IsPolynomialMap Ψ) (hΘ : IsPolynomialMap Θ) :
    IsPolynomialMap (fun u ↦ (Ψ u).prod (Θ u)) := by
  let L : ((W →ₗ[ℝ] Y₁) × (W →ₗ[ℝ] Y₂)) →ₗ[ℝ] (W →ₗ[ℝ] Y₁ × Y₂) :=
    { toFun := fun pq ↦ pq.1.prod pq.2, map_add' := fun _ _ ↦ by ext <;> simp,
      map_smul' := fun _ _ ↦ by ext <;> simp }
  exact (LinearMap.isPolynomialMap L).comp (hΨ.prodMk hΘ)
private lemma dense_zariski_subtype_of_nonempty_inter {Z O : Set U} (hZ : IsIrreducibleVariety Z)
    (hO : @IsOpen U (Module.zariskiTopology ℝ U) O) (hne : (Z ∩ O).Nonempty) :
    @Dense Z (@instTopologicalSpaceSubtype U (· ∈ Z) (Module.zariskiTopology ℝ U))
      (Subtype.val ⁻¹' O) := by
  let _ : TopologicalSpace U := Module.zariskiTopology ℝ U
  obtain ⟨u₀, hu₀Z, hu₀O⟩ := hne; intro ⟨z, hzZ⟩; rw [mem_closure_iff]; intro V_sub hV_open hzV
  obtain ⟨V_amb, hV_amb, rfl⟩ := isOpen_induced_iff.mp hV_open
  obtain ⟨w, hwZ, hwV, hwO⟩ :=
    hZ.isIrreducible.2 V_amb O hV_amb hO ⟨z, hzZ, hzV⟩ ⟨u₀, hu₀Z, hu₀O⟩
  exact ⟨⟨w, hwZ⟩, hwV, hwO⟩
/-- On any irreducible variety $Z \subseteq U$ and polynomial families
$\Psi : U \to (W \to_{\mathbb{R}} Y_1)$, $\Theta : U \to (W \to_{\mathbb{R}} Y_2)$, there exists a
Zariski-open locus $O_{\max} \subseteq U$ intersecting $Z$ nonemptily (depending only on $\Psi$)
such that $Z \cap O_{\max} \cap \{u \mid \mathrm{rank}(\Theta(u)|_{\ker \Psi(u)}) > R\}$ is the
trace on $Z$ of a Zariski-open subset of $U$. -/
theorem isOpen_zariski_restrictedRank_gt {Z : Set U} (hZ : IsIrreducibleVariety Z)
    {Ψ : U → (W →ₗ[ℝ] Y₁)} {Θ : U → (W →ₗ[ℝ] Y₂)} (hΨ : IsPolynomialMap Ψ)
    (hΘ : IsPolynomialMap Θ) (R : ℕ) :
    ∃ O_max O_R : Set U, @IsOpen U (Module.zariskiTopology ℝ U) O_max ∧ (Z ∩ O_max).Nonempty ∧
      (∀ u₁ u₂ : U, Ψ u₁ = Ψ u₂ → (u₁ ∈ O_max ↔ u₂ ∈ O_max)) ∧
      @IsOpen U (Module.zariskiTopology ℝ U) O_R ∧ ∀ u ∈ Z, u ∈ O_R ↔ u ∈ O_max ∧
        R < Module.finrank ℝ (LinearMap.range ((Θ u).comp (LinearMap.ker (Ψ u)).subtype)) := by
  classical
  let _ : TopologicalSpace U := Module.zariskiTopology ℝ U
  let rk : U → ℕ := fun u ↦ Module.finrank ℝ (LinearMap.range (Ψ u))
  have hrk_le (u : U) : rk u ≤ Module.finrank ℝ W := by
    have h := LinearMap.finrank_range_add_finrank_ker (Ψ u); dsimp only [rk]; omega
  let vals : Finset ℕ := (Finset.range (Module.finrank ℝ W + 1)).filter fun d ↦ ∃ u ∈ Z, rk u = d
  have hvals_ne : vals.Nonempty := by
    obtain ⟨u₁, hu₁⟩ := hZ.isIrreducible.1
    exact ⟨rk u₁, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le u₁)), u₁, hu₁, rfl⟩⟩
  let d_max : ℕ := vals.max' hvals_ne
  obtain ⟨u₀, hu₀Z, hu₀_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem vals hvals_ne)).2
  have hle_max (u : U) (hu : u ∈ Z) : rk u ≤ d_max := Finset.le_max' vals (rk u)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le u)), u, hu, rfl⟩)
  let O_max : Set U := {u : U | d_max ≤ rk u}
  let O_R := O_max ∩ {u : U | d_max + R + 1 ≤ Module.finrank ℝ (LinearMap.range ((Ψ u).prod (Θ u)))}
  have hO_max_open : IsOpen O_max := isOpen_zariski_le_finrank_range hΨ d_max
  have hO_prod_open := isOpen_zariski_le_finrank_range (isPolynomialMap_linearMap_prod hΨ hΘ)
    (d_max + R + 1)
  refine ⟨O_max, O_R, hO_max_open, ⟨u₀, hu₀Z, hu₀_eq.ge⟩,
    fun u₁ u₂ h ↦ by dsimp only [O_max, rk, Set.mem_ofPred_eq]; rw [h],
    hO_max_open.inter hO_prod_open, fun u huZ ↦ ?_⟩
  have hident := finrank_range_comp_ker_subtype_add (Ψ u) (Θ u)
  constructor <;> rintro ⟨hu_max, hu_cond⟩ <;>
    have hd : Module.finrank ℝ (LinearMap.range (Ψ u)) = d_max := le_antisymm (hle_max u huZ) hu_max
  · exact ⟨hu_max, by dsimp only [Set.mem_ofPred_eq] at hu_cond; omega⟩
  · exact ⟨hu_max, by dsimp only [Set.mem_ofPred_eq]; omega⟩
/-- Generic restricted-rank criterion on an irreducible variety $Z$: exhibiting a single witness
$u_0 \in Z \cap O_{\max}$ with $\mathrm{rank}(\Theta(u_0)|_{\ker \Psi(u_0)}) > R$ establishes
`HoldsGenericallyOn Z (fun u ↦ R < rank(Θ(u)|_{ker Ψ(u)}))`. -/
theorem holdsGenericallyOn_restrictedRank_gt {Z : Set U} (hZ : IsIrreducibleVariety Z)
    {Ψ : U → (W →ₗ[ℝ] Y₁)} {Θ : U → (W →ₗ[ℝ] Y₂)} (hΨ : IsPolynomialMap Ψ)
    (hΘ : IsPolynomialMap Θ) (R : ℕ) :
    ∃ O_max : Set U, @IsOpen U (Module.zariskiTopology ℝ U) O_max ∧ (Z ∩ O_max).Nonempty ∧
      (∀ u₁ u₂ : U, Ψ u₁ = Ψ u₂ → (u₁ ∈ O_max ↔ u₂ ∈ O_max)) ∧
      ((∃ u₀ ∈ Z ∩ O_max,
          R < Module.finrank ℝ (LinearMap.range ((Θ u₀).comp (LinearMap.ker (Ψ u₀)).subtype))) →
        HoldsGenericallyOn Z (fun u ↦
          R < Module.finrank ℝ (LinearMap.range ((Θ u).comp (LinearMap.ker (Ψ u)).subtype)))) := by
  obtain ⟨O_max, O_R, hO_max, hne_max, hinv, hO_R, hiff⟩ :=
    isOpen_zariski_restrictedRank_gt hZ hΨ hΘ R
  refine ⟨O_max, hO_max, hne_max, hinv, fun ⟨u₀, ⟨hu₀Z, hu₀_max⟩, hu₀_gt⟩ ↦ ?_⟩
  rw [holdsGenericallyOn_iff]
  exact ⟨O_R, hO_R, dense_zariski_subtype_of_nonempty_inter hZ hO_R
    ⟨u₀, hu₀Z, (hiff u₀ hu₀Z).mpr ⟨hu₀_max, hu₀_gt⟩⟩,
    fun u ⟨huZ, huOR⟩ ↦ ((hiff u huZ).mp huOR).2⟩
end ZariskiRankOpenness
/-! ### Rising-factorial recurrence bounds and colexicographic multi-index order -/
section ColexAndCombinatorics
private lemma choose_mul_factorial_choose_le {N S b : ℕ} (hS : 1 ≤ S) :
    Nat.choose (N + b - 1) b * ((S - 1).factorial * Nat.choose (N + S - 2) (S - 1)) ≤
      (S + b - 1).factorial * Nat.choose (N + S + b - 2) (S + b - 1) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos b)
  have hS1 : N + (S - 1) - 1 = N + S - 2 := by omega
  have hS2 : S - 1 + b = S + b - 1 := by omega
  have hS3 : N + (S + b - 1) - 1 = N + S + b - 2 := by omega
  calc b.factorial *
        (Nat.choose (N + b - 1) b * ((S - 1).factorial * Nat.choose (N + S - 2) (S - 1)))
    _ = (b.factorial * Nat.choose (N + b - 1) b) *
          ((S - 1).factorial * Nat.choose (N + (S - 1) - 1) (S - 1)) := by rw [hS1]; ring
    _ = N.ascFactorial (S - 1) * N.ascFactorial b := by
        rw [← Nat.ascFactorial_eq_factorial_mul_choose',
          ← Nat.ascFactorial_eq_factorial_mul_choose', Nat.mul_comm]
    _ ≤ N.ascFactorial (S - 1) * (N + (S - 1)).ascFactorial b :=
        Nat.mul_le_mul_left _ (Nat.ascFactorial_le b (Nat.le_add_right N (S - 1)))
    _ = N.ascFactorial (S - 1 + b) := Nat.ascFactorial_mul_ascFactorial N (S - 1) b
    _ = 1 * ((S + b - 1).factorial * Nat.choose (N + S + b - 2) (S + b - 1)) := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose', hS2, hS3, Nat.one_mul]
    _ ≤ b.factorial * ((S + b - 1).factorial * Nat.choose (N + S + b - 2) (S + b - 1)) :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos b)
private def prefixDeg {r κ : ℕ} (β : HomogeneousIndex r κ) (k : ℕ) : ℕ :=
  ∑ i : Fin r with i.1 ≤ k, β.1 i
private def suffixDeg {r κ : ℕ} (β : HomogeneousIndex r κ) (k : ℕ) : ℕ :=
  ∑ i : Fin r with k < i.1, β.1 i
private lemma prefixDeg_add_suffixDeg {r κ : ℕ} (β : HomogeneousIndex r κ) (k : ℕ) :
    prefixDeg β k + suffixDeg β k = κ := by
  simpa only [prefixDeg, suffixDeg, not_le, β.2] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ i.1 ≤ k) β.1
private lemma prefixDeg_succ {r κ : ℕ} (β : HomogeneousIndex r κ) {k : ℕ} (hk : k + 1 < r) :
    prefixDeg β (k + 1) = prefixDeg β k + β.1 ⟨k + 1, hk⟩ := by
  rw [prefixDeg, prefixDeg]
  have hset : (Finset.univ.filter fun i : Fin r ↦ i.1 ≤ k + 1) =
      insert ⟨k + 1, hk⟩ (Finset.univ.filter fun i : Fin r ↦ i.1 ≤ k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), Nat.add_comm]
private lemma prefixDeg_mono {r κ : ℕ} (β : HomogeneousIndex r κ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    prefixDeg β k₁ ≤ prefixDeg β k₂ := Finset.sum_le_sum_of_subset fun i hi ↦ by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
private lemma prefixDeg_last {r κ : ℕ} (hr : 1 ≤ r) (β : HomogeneousIndex r κ) :
    prefixDeg β (r - 1) = κ := (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; have := i.2; omega).trans β.2
private def iteratedRankBound (N : ℕ) {r κ : ℕ} (β : HomogeneousIndex r κ) (i₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if k < i₀ then 0 else if hk : k + 1 < r then
      Nat.choose (N + β.1 ⟨k + 1, hk⟩ - 1) (β.1 ⟨k + 1, hk⟩) *
        (iteratedRankBound N β i₀ k + Nat.choose (N + prefixDeg β k - 2) (prefixDeg β k - 1))
    else 0
private lemma iteratedRankBound_eq_zero_of_le (N : ℕ) {r κ : ℕ} (β : HomogeneousIndex r κ)
    {i₀ k : ℕ} (hk : k ≤ i₀) : iteratedRankBound N β i₀ k = 0 := by
  cases k with | zero => rfl | succ k' => simp [iteratedRankBound, Nat.lt_of_succ_le hk]
private lemma iteratedRankBound_succ (N : ℕ) {r κ : ℕ} (β : HomogeneousIndex r κ)
    {i₀ k : ℕ} (hi₀ : i₀ ≤ k) (hk : k + 1 < r) :
    iteratedRankBound N β i₀ (k + 1) = Nat.choose (N + β.1 ⟨k + 1, hk⟩ - 1) (β.1 ⟨k + 1, hk⟩) *
      (iteratedRankBound N β i₀ k + Nat.choose (N + prefixDeg β k - 2) (prefixDeg β k - 1)) := by
  simp [iteratedRankBound, not_lt.mpr hi₀, hk]
private lemma iteratedRankBound_le (N : ℕ) {r κ : ℕ} (β : HomogeneousIndex r κ) {i₀ : ℕ}
    (hS₀ : 1 ≤ prefixDeg β i₀) : ∀ k : ℕ, i₀ ≤ k → k < r →
      iteratedRankBound N β i₀ k ≤ (k - i₀) * (prefixDeg β k - 1).factorial *
        Nat.choose (N + prefixDeg β k - 2) (prefixDeg β k - 1)
  | 0, hi₀, _ => by have h0 := Nat.eq_zero_of_le_zero hi₀; subst h0; simp [iteratedRankBound]
  | k + 1, hi₀, hk => by
      rcases eq_or_lt_of_le hi₀ with rfl | hlt
      · simp [iteratedRankBound_eq_zero_of_le N β (le_refl (k + 1))]
      · have hik : i₀ ≤ k := Nat.lt_succ_iff.mp hlt
        have ih := iteratedRankBound_le N β hS₀ k hik (Nat.lt_of_succ_lt hk)
        have hSk : 1 ≤ prefixDeg β k := le_trans hS₀ (prefixDeg_mono β hik)
        set Ck := Nat.choose (N + prefixDeg β k - 2) (prefixDeg β k - 1)
        set Fk := (prefixDeg β k - 1).factorial
        have hsum_le : iteratedRankBound N β i₀ k + Ck ≤ (k - i₀ + 1) * (Fk * Ck) := by
          have h1 : 1 * Ck ≤ Fk * Ck := Nat.mul_le_mul_right Ck (Nat.factorial_pos _)
          have h2 : (k - i₀) * Fk * Ck + Fk * Ck = (k - i₀ + 1) * (Fk * Ck) := by ring
          omega
        rw [iteratedRankBound_succ N β hik hk, prefixDeg_succ β hk,
          show k + 1 - i₀ = k - i₀ + 1 by omega]
        have hstep := choose_mul_factorial_choose_le (N := N) (b := β.1 ⟨k + 1, hk⟩) hSk
        calc Nat.choose (N + β.1 ⟨k + 1, hk⟩ - 1) (β.1 ⟨k + 1, hk⟩) *
              (iteratedRankBound N β i₀ k + Ck)
          _ ≤ (k - i₀ + 1) *
                (Nat.choose (N + β.1 ⟨k + 1, hk⟩ - 1) (β.1 ⟨k + 1, hk⟩) * (Fk * Ck)) := by
                have := Nat.mul_le_mul_left (Nat.choose (N + β.1 ⟨k + 1, hk⟩ - 1) (β.1 ⟨k + 1, hk⟩))
                  hsum_le; linarith
          _ ≤ (k - i₀ + 1) * ((prefixDeg β k + β.1 ⟨k + 1, hk⟩ - 1).factorial *
                Nat.choose (N + prefixDeg β k + β.1 ⟨k + 1, hk⟩ - 2)
                  (prefixDeg β k + β.1 ⟨k + 1, hk⟩ - 1)) := Nat.mul_le_mul_left _ hstep
          _ = (k - i₀ + 1) * (prefixDeg β k + β.1 ⟨k + 1, hk⟩ - 1).factorial *
                Nat.choose (N + (prefixDeg β k + β.1 ⟨k + 1, hk⟩) - 2)
                  (prefixDeg β k + β.1 ⟨k + 1, hk⟩ - 1) := by
                rw [← Nat.add_assoc N (prefixDeg β k), Nat.mul_assoc]
private lemma iteratedRankBound_last_lt {N r κ : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hκ : 1 ≤ κ)
    (β : HomogeneousIndex r κ) (i₀ : Fin r) (hS₀ : 1 ≤ prefixDeg β i₀.1) :
    iteratedRankBound N β i₀.1 (r - 1) <
      r * (κ - 1).factorial * Nat.choose (N + κ - 2) (κ - 1) := by
  have hi₀_lt : i₀.1 < r := i₀.2
  have hle := iteratedRankBound_le N β hS₀ (r - 1) (by omega) (by omega)
  rw [prefixDeg_last hr β] at hle
  have hpos : 0 < (κ - 1).factorial * Nat.choose (N + κ - 2) (κ - 1) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega))
  have hlt := Nat.mul_lt_mul_of_pos_right (show r - 1 - i₀.1 < r by omega) hpos
  linarith [hle]
private def colexKey {r κ : ℕ} (α : HomogeneousIndex r κ) : Lex (Fin r → ℕ) :=
  toLex (fun m : Fin r ↦ α.1 m.rev)
private lemma colexKey_injective {r κ : ℕ} : Function.Injective (colexKey (r := r) (κ := κ)) := by
  intro α β h
  have hfun : (fun m : Fin r ↦ α.1 m.rev) = fun m : Fin r ↦ β.1 m.rev :=
    ofLex_inj.mp (congrArg ofLex h)
  exact HomogeneousIndex.ext (funext fun i ↦ by simpa using congrFun hfun i.rev)
private lemma exists_gt_index_of_colexKey_lt {r κ : ℕ} {β α : HomogeneousIndex r κ}
    {i₀ : Fin r} (hi₀ : ∀ i : Fin r, i < i₀ → β.1 i = 0) (hlt : colexKey β < colexKey α) :
    ∃ j : Fin r, i₀ < j ∧ (∀ l : Fin r, j < l → α.1 l = β.1 l) ∧ β.1 j + 1 ≤ α.1 j := by
  obtain ⟨m₀, hm_eq, hm_lt⟩ :
      ∃ m₀ : Fin r, (∀ m : Fin r, m < m₀ → β.1 m.rev = α.1 m.rev) ∧ β.1 m₀.rev < α.1 m₀.rev := hlt
  let j : Fin r := m₀.rev
  have hj_tail (l : Fin r) (hjl : j < l) : α.1 l = β.1 l := by
    have hrev : l.rev < m₀ := by simpa only [j, Fin.rev_rev] using Fin.rev_lt_rev.mpr hjl
    simpa only [Fin.rev_rev] using (hm_eq l.rev hrev).symm
  have hj_gt : i₀ < j := by
    by_contra hnot; have hji₀ : j ≤ i₀ := le_of_not_gt hnot
    have hpre_eq : prefixDeg α j.1 = prefixDeg β j.1 := by
      have hα := prefixDeg_add_suffixDeg α j.1; have hβ := prefixDeg_add_suffixDeg β j.1
      have hsuf : suffixDeg α j.1 = suffixDeg β j.1 :=
        Finset.sum_congr rfl fun l hl ↦ hj_tail l (Finset.mem_filter.mp hl).2
      omega
    have hpre_β : prefixDeg β j.1 = β.1 j := by
      rw [prefixDeg, Finset.sum_eq_single j]
      · exact fun l hl hlj ↦
          hi₀ l (lt_of_lt_of_le (lt_of_le_of_ne (Finset.mem_filter.mp hl).2 hlj) hji₀)
      · exact fun hj_not ↦ False.elim (hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩))
    have hαj_le := Finset.single_le_sum (f := α.1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩ : j ∈ Finset.univ.filter (·.1 ≤ j.1))
    change α.1 j ≤ prefixDeg α j.1 at hαj_le; change β.1 j < α.1 j at hm_lt; omega
  exact ⟨j, hj_gt, hj_tail, hm_lt⟩
end ColexAndCombinatorics
/-! ### Colexicographic dual isolation along non-degenerate conic varieties -/
section ColexDualIsolation
@[simp] private lemma symmTensorCast_trans {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d₁ d₂ d₃ : ℕ} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃) (z : SymmTensor V d₁) :
    symmTensorCast h₂ (symmTensorCast h₁ z) = symmTensorCast (h₁.trans h₂) z := by
  subst h₁; subst h₂; rfl
private lemma prod_finset_mem_homogeneousSubmodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r : ℕ} (s : Finset (Fin r)) (v : Fin r → V) (f : Fin r → ℕ) :
    (∏ j ∈ s, SymmetricAlgebra.ι ℝ V (v j) ^ f j) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ V (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]; refine SetLike.mul_mem_graded ?_ ih
    simpa only [smul_eq_mul, mul_one] using
      SetLike.pow_mem_graded (f a) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℝ V (v a))
private noncomputable def partialTupleProd {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    (s : Finset (Fin r)) (f : Fin r → ℕ) (v : Fin r → V) : SymmTensor V (∑ j ∈ s, f j) :=
  (symmToAlgebra (V := V) (∑ j ∈ s, f j)).symm
    ⟨∏ j ∈ s, SymmetricAlgebra.ι ℝ V (v j) ^ f j, prod_finset_mem_homogeneousSubmodule s v f⟩
private lemma symmToAlgLinear_partialTupleProd {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    (s : Finset (Fin r)) (f : Fin r → ℕ) (v : Fin r → V) :
    symmToAlgLinear (∑ j ∈ s, f j) (partialTupleProd s f v) =
      ∏ j ∈ s, SymmetricAlgebra.ι ℝ V (v j) ^ f j := by
  rw [partialTupleProd, ← coe_symmToAlgebra_apply, LinearEquiv.apply_symm_apply]
private lemma partialTupleProd_congr {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    (s : Finset (Fin r)) (f : Fin r → ℕ) {v₁ v₂ : Fin r → V} (h : ∀ j ∈ s, v₁ j = v₂ j) :
    partialTupleProd s f v₁ = partialTupleProd s f v₂ := ext_symmToAlgebra <| by
  rw [symmToAlgLinear_partialTupleProd, symmToAlgLinear_partialTupleProd]
  exact Finset.prod_congr rfl fun j hj ↦ by rw [h j hj]
private lemma isPolynomialMap_partialTupleProd {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {r : ℕ} (s : Finset (Fin r)) (f : Fin r → ℕ) :
    IsPolynomialMap (partialTupleProd (V := V) s f) := by
  induction s using Finset.induction_on with
  | empty =>
    convert isPolynomialMap_const (W := Fin r → V) (partialTupleProd (V := V) ∅ f 0) using 1
    funext v; exact partialTupleProd_congr ∅ f fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  | insert a s ha ih =>
    have hcast : ∑ j ∈ insert a s, f j = f a + ∑ j ∈ s, f j := Finset.sum_insert ha
    have hstep := (LinearMap.isPolynomialMap (symmTensorCast hcast.symm).toLinearMap).comp
      (isPolynomialMap_symmMul.comp (((isPolynomialMap_pureSymmTensor (V := V) (f a)).comp
        (LinearMap.isPolynomialMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ V) a))).prodMk
        ih))
    convert hstep using 1; funext v; dsimp only [Function.comp_apply]; rw [LinearEquiv.coe_coe]
    apply ext_symmToAlgebra
    rw [symmToAlgLinear_partialTupleProd, symmToAlgLinear_symmTensorCast, symmToAlgLinear_symmMul,
      symmToAlgLinear_pureSymmTensor, LinearMap.proj_apply, symmToAlgLinear_partialTupleProd,
      Finset.prod_insert ha]
private noncomputable def contractRight {V : Type*} [AddCommGroup V] [Module ℝ V] {κ d₁ d₂ : ℕ}
    (K : Submodule ℝ (SymmTensor V κ)) (h : d₁ + d₂ = κ) : SymmTensor V d₂ →ₗ[ℝ]
      (Module.Dual ℝ (SymmTensor V κ ⧸ K) →ₗ[ℝ] Module.Dual ℝ (SymmTensor V d₁)) where
  toFun w :=
    { toFun := fun ℓ ↦
        { toFun := fun z ↦ ℓ (K.mkQ (symmTensorCast h (symmMul z w)))
          map_add' := fun _ _ ↦ by simp [map_add], map_smul' := fun _ _ ↦ by simp [map_smul] }
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]
@[simp] private lemma contractRight_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {κ d₁ d₂ : ℕ}
    (K : Submodule ℝ (SymmTensor V κ)) (h : d₁ + d₂ = κ) (w : SymmTensor V d₂)
    (ℓ : Module.Dual ℝ (SymmTensor V κ ⧸ K)) (z : SymmTensor V d₁) :
    contractRight K h w ℓ z = ℓ (K.mkQ (symmTensorCast h (symmMul z w))) := rfl
private lemma exists_fin_mem_span_eq_top {V E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A : Set V} {f : V → E} (hspan : Submodule.span ℝ (f '' A) = ⊤) :
    ∃ x : Fin (Module.finrank ℝ E) → V,
      (∀ m, x m ∈ A) ∧ Submodule.span ℝ (Set.range fun m ↦ f (x m)) = ⊤ := by
  obtain ⟨ι, a, _, hsp, hli⟩ := exists_linearIndependent' ℝ (fun p : A ↦ f p.1)
  have hrng : Set.range (fun p : A ↦ f p.1) = f '' A := by
    ext y; exact ⟨fun ⟨⟨v, hv⟩, hfv⟩ ↦ ⟨v, hv, hfv⟩, fun ⟨v, hv, hfv⟩ ↦ ⟨⟨v, hv⟩, hfv⟩⟩
  rw [hrng, hspan] at hsp; let bE : Module.Basis ι ℝ E := Module.Basis.mk hli hsp.ge
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex bE
  let e := (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bE).symm).symm
  refine ⟨fun m ↦ (a (e m)).1, fun m ↦ (a (e m)).2, ?_⟩
  have heq : Set.range (fun m ↦ f (a (e m)).1) = Set.range ((fun p : A ↦ f p.1) ∘ a) := by
    ext y; exact ⟨fun ⟨m, hm⟩ ↦ ⟨e m, hm⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩⟩
  rwa [heq]
private lemma isPolynomialMap_update {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {r : ℕ} (v₀ : Fin r → V) (j : Fin r) :
    IsPolynomialMap (fun x : V ↦ Function.update v₀ j x) := by
  have heq : (fun x : V ↦ Function.update v₀ j x) =
      fun x : V ↦ v₀ + LinearMap.single ℝ (fun _ : Fin r ↦ V) j (x - v₀ j) := by
    funext x i; by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij, Pi.single_eq_of_ne hij]
  rw [heq]; exact (isPolynomialMap_const v₀).add
    ((LinearMap.isPolynomialMap (LinearMap.single ℝ (fun _ : Fin r ↦ V) j)).comp
      (isPolynomialMap_id.sub (isPolynomialMap_const (v₀ j))))
private lemma exists_apply_ne_zero_of_finrank_range_pos {U Y : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Y] [Module ℝ Y] {f : U →ₗ[ℝ] Y}
    (hpos : 0 < Module.finrank ℝ (LinearMap.range f)) : ∃ u : U, f u ≠ 0 := by
  by_contra! hall; have hf0 : f = 0 := LinearMap.ext hall
  rw [hf0, LinearMap.range_zero, finrank_bot] at hpos; omega
private lemma prod_fin_split_at {M : Type*} [CommMonoid M] {r : ℕ} (g : Fin r → M) (i₀ : Fin r) :
    (∏ l : Fin r, g l) = g i₀ * ((∏ l ∈ Finset.univ.filter (· < i₀), g l) *
      ∏ l ∈ Finset.univ.filter (fun l : Fin r ↦ i₀.1 < l.1), g l) := by
  have huniv : (Finset.univ : Finset (Fin r)) = insert i₀ ((Finset.univ.filter (· < i₀)) ∪
      Finset.univ.filter (fun l : Fin r ↦ i₀.1 < l.1)) := by
    ext l; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff, Fin.lt_def, Fin.ext_iff]; omega
  have hdisj : Disjoint (Finset.univ.filter (· < i₀))
      (Finset.univ.filter (fun l : Fin r ↦ i₀.1 < l.1)) := Finset.disjoint_left.mpr fun l h₁ h₂ ↦ by
    have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
  conv_lhs => rw [huniv]
  rw [Finset.prod_insert (by simp), Finset.prod_union hdisj]
private abbrev SymmDual (V : Type*) [AddCommGroup V] [Module ℝ V] (d : ℕ) :=
  Module.Dual ℝ (SymmTensor V d)
section FixedBetaAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {r κ : ℕ} (K : Submodule ℝ (SymmTensor V κ)) (β : HomogeneousIndex r κ)
private abbrev QuotDual := Module.Dual ℝ (SymmTensor V κ ⧸ K)
private def tailSetGe (j : Fin r) : Finset (Fin r) := Finset.univ.filter fun l : Fin r ↦ j ≤ l
private def tailSetGt (k : ℕ) : Finset (Fin r) := Finset.univ.filter fun l : Fin r ↦ k < l.1
private def bumpExp (j : Fin r) : Fin r → ℕ := Function.update β.1 j (β.1 j + 1)
private lemma ann_deg_eq {j : Fin r} (hj : 1 ≤ j.1) (hpre : 1 ≤ prefixDeg β (j.1 - 1)) :
    (prefixDeg β (j.1 - 1) - 1) + ∑ l ∈ tailSetGe j, bumpExp β j l = κ := by
  have hj_lt : j.1 < r := j.2
  have hset : tailSetGe j = insert j (tailSetGt (r := r) j.1) := by
    ext l; simp only [tailSetGe, tailSetGt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
  have hj_not : j ∉ tailSetGt (r := r) j.1 := by simp [tailSetGt]
  rw [hset, Finset.sum_insert hj_not]
  have hrest : ∑ l ∈ tailSetGt (r := r) j.1, bumpExp β j l = suffixDeg β j.1 :=
    Finset.sum_congr rfl fun l hl ↦ by
      simp [bumpExp, Function.update_of_ne (fun h : l = j ↦ hj_not (h ▸ hl))]
  have hk : (j.1 - 1) + 1 < r := by omega
  have hpre_j := prefixDeg_succ β hk; have hj_val : (j.1 - 1) + 1 = j.1 := by omega
  have hj_fin : (⟨(j.1 - 1) + 1, hk⟩ : Fin r) = j := Fin.ext hj_val
  rw [hj_fin] at hpre_j; rw [hj_val] at hpre_j
  have hbj : bumpExp β j j = β.1 j + 1 := by simp [bumpExp]
  have htot := prefixDeg_add_suffixDeg β j.1; rw [hbj, hrest]; omega
private noncomputable def annMap {j : Fin r} (hj : 1 ≤ j.1) (hpre : 1 ≤ prefixDeg β (j.1 - 1))
    (v : Fin r → V) : QuotDual K →ₗ[ℝ] SymmDual V (prefixDeg β (j.1 - 1) - 1) :=
  contractRight K (ann_deg_eq β hj hpre) (partialTupleProd (tailSetGe j) (bumpExp β j) v)
private lemma annMap_update_of_lt {j : Fin r} (hj : 1 ≤ j.1) (hpre : 1 ≤ prefixDeg β (j.1 - 1))
    (v : Fin r → V) {m : Fin r} (hmj : m < j) (x : V) :
    annMap K β hj hpre (Function.update v m x) = annMap K β hj hpre v := by
  simp only [annMap]; congr 1; exact partialTupleProd_congr _ _ fun l hl ↦
    Function.update_of_ne (lt_of_lt_of_le hmj (Finset.mem_filter.mp hl).2).ne' x v
private lemma stage_deg_eq (k : ℕ) : prefixDeg β k + ∑ l ∈ tailSetGt (r := r) k, β.1 l = κ :=
  prefixDeg_add_suffixDeg β k
private noncomputable def stageEvalMap (k : ℕ) (v : Fin r → V) :
    QuotDual K →ₗ[ℝ] SymmDual V (prefixDeg β k) :=
  contractRight K (stage_deg_eq β k) (partialTupleProd (tailSetGt k) β.1 v)
private lemma stageEvalMap_update_of_le (k : ℕ) (v : Fin r → V) {m : Fin r} (hmk : m.1 ≤ k)
    (x : V) : stageEvalMap K β k (Function.update v m x) = stageEvalMap K β k v := by
  simp only [stageEvalMap]; congr 1
  refine partialTupleProd_congr _ _ fun l hl ↦ Function.update_of_ne ?_ x v
  have hkl : k < l.1 := (Finset.mem_filter.mp hl).2; exact fun h ↦ by subst h; omega
private lemma stageEvalMap_step {k : ℕ} (hk : k + 1 < r) (v : Fin r → V)
    (ℓ : QuotDual K) (z : SymmTensor V (prefixDeg β k)) :
    stageEvalMap K β k v ℓ z = stageEvalMap K β (k + 1) v ℓ
      (symmTensorCast (prefixDeg_succ β hk).symm
        (symmMul z (pureSymmTensor (β.1 ⟨k + 1, hk⟩) (v ⟨k + 1, hk⟩)))) := by
  simp only [stageEvalMap, contractRight_apply]; congr 2; apply ext_symmToAlgebra
  rw [symmToAlgLinear_symmTensorCast, symmToAlgLinear_symmMul, symmToAlgLinear_partialTupleProd,
    symmToAlgLinear_symmTensorCast, symmToAlgLinear_symmMul, symmToAlgLinear_symmTensorCast,
    symmToAlgLinear_symmMul, symmToAlgLinear_pureSymmTensor, symmToAlgLinear_partialTupleProd]
  let j : Fin r := ⟨k + 1, hk⟩
  have hset : tailSetGt (r := r) k = insert j (tailSetGt (r := r) (k + 1)) := by
    ext l; simp only [tailSetGt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, j]; omega
  rw [hset, Finset.prod_insert (by simp [tailSetGt, j]), mul_assoc]
private noncomputable def stageAnnMap (i₀ : Fin r) (hS₀ : 1 ≤ prefixDeg β i₀.1)
    (k : ℕ) (hik : i₀.1 ≤ k) (v : Fin r → V) :
    QuotDual K →ₗ[ℝ] ∀ j : {j : Fin r // k < j.1}, SymmDual V (prefixDeg β (j.1.1 - 1) - 1) :=
  LinearMap.pi fun j ↦ annMap K β (by have := j.2; omega)
    (le_trans hS₀ (prefixDeg_mono β (by have := j.2; omega))) v
private lemma ker_stageAnnMap_step (i₀ : Fin r) (hS₀ : 1 ≤ prefixDeg β i₀.1)
    {k : ℕ} (hik : i₀.1 ≤ k) (hk : k + 1 < r) (v : Fin r → V) (x : V) :
    LinearMap.ker (stageAnnMap K β i₀ hS₀ k hik (Function.update v ⟨k + 1, hk⟩ x)) =
      LinearMap.ker (stageAnnMap K β i₀ hS₀ (k + 1) (Nat.le_succ_of_le hik) v) ⊓
        LinearMap.ker (annMap K β (j := ⟨k + 1, hk⟩) (Nat.succ_pos k)
          (le_trans hS₀ (prefixDeg_mono β hik)) (Function.update v ⟨k + 1, hk⟩ x)) := by
  ext ℓ; rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker]
  refine ⟨fun hall ↦ ⟨funext fun ⟨j, hj⟩ ↦ ?_, congrFun hall ⟨⟨k + 1, hk⟩, Nat.lt_succ_self k⟩⟩,
    fun ⟨hgt, heq⟩ ↦ funext fun ⟨j, hj⟩ ↦ ?_⟩
  · have hjm : (⟨k + 1, hk⟩ : Fin r) < j := hj
    simpa only [stageAnnMap, LinearMap.pi_apply, Pi.zero_apply,
      annMap_update_of_lt K β _ _ v hjm x] using congrFun hall ⟨j, Nat.lt_of_succ_lt hj⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hkj | hlt
    · have hjeq : j = ⟨k + 1, hk⟩ := Fin.ext hkj.symm; subst hjeq; exact heq
    · have hjm : (⟨k + 1, hk⟩ : Fin r) < j := hlt
      simpa only [stageAnnMap, LinearMap.pi_apply, Pi.zero_apply,
        annMap_update_of_lt K β _ _ v hjm x] using congrFun hgt ⟨j, hlt⟩
private lemma stageEvalMap_zero_pureSymmTensor {i₀ : Fin r}
    (hi₀_zero : ∀ i : Fin r, i < i₀ → β.1 i = 0) (hpre_eq : prefixDeg β i₀.1 = β.1 i₀)
    (v : Fin r → V) (ℓ : QuotDual K) :
    stageEvalMap K β i₀.1 v ℓ (symmTensorCast hpre_eq.symm (pureSymmTensor (β.1 i₀) (v i₀))) =
      ℓ (K.mkQ (symmTupleProd v β)) := by
  simp only [stageEvalMap, contractRight_apply]; congr 2; apply ext_symmToAlgebra
  rw [symmToAlgLinear_symmTensorCast, symmToAlgLinear_symmMul, symmToAlgLinear_symmTensorCast,
    symmToAlgLinear_pureSymmTensor, symmToAlgLinear_partialTupleProd, symmToAlgLinear_symmTupleProd,
    prod_fin_split_at (fun l ↦ SymmetricAlgebra.ι ℝ V (v l) ^ β.1 l) i₀]
  have hpre_prod : ∏ l ∈ Finset.univ.filter (· < i₀), SymmetricAlgebra.ι ℝ V (v l) ^ β.1 l = 1 :=
    Finset.prod_eq_one fun l hl ↦ by rw [hi₀_zero l (Finset.mem_filter.mp hl).2, pow_zero]
  rw [hpre_prod, one_mul]; rfl
private lemma ann_symmTupleProd_of_colexKey_lt {i₀ : Fin r}
    (hi₀_zero : ∀ i : Fin r, i < i₀ → β.1 i = 0) (hS₀ : 1 ≤ prefixDeg β i₀.1)
    {v : Fin r → V} {ℓ : QuotDual K}
    (hker : ℓ ∈ LinearMap.ker (stageAnnMap K β i₀ hS₀ i₀.1 (le_refl i₀.1) v))
    {α : HomogeneousIndex r κ} (hlt : colexKey β < colexKey α) :
    ℓ (K.mkQ (symmTupleProd v α)) = 0 := by
  obtain ⟨j, hj_gt, hj_tail, hj_le⟩ := exists_gt_index_of_colexKey_lt hi₀_zero hlt
  let g : Fin r → ℕ := fun l ↦
    if l < j then α.1 l else if l = j then α.1 j - (β.1 j + 1) else 0
  have hsplit_pt (l : Fin r) : g l + (if j ≤ l then bumpExp β j l else 0) = α.1 l := by
    rcases lt_trichotomy l j with hlj | rfl | hjl
    · simp [g, hlj, not_le.mpr hlj]
    · simp only [g, lt_irrefl, ↓reduceIte, le_refl, bumpExp, Function.update_self]; omega
    · simp only [g, not_lt.mpr hjl.le, hjl.ne', ↓reduceIte, hjl.le, bumpExp,
        Function.update_of_ne hjl.ne', Nat.zero_add]; exact (hj_tail l hjl).symm
  have hj1 : 1 ≤ j.1 := by change i₀.1 < j.1 at hj_gt; omega
  have hpre : 1 ≤ prefixDeg β (j.1 - 1) :=
    le_trans hS₀ (prefixDeg_mono β (by change i₀.1 < j.1 at hj_gt; omega))
  have hg_sum : ∑ l : Fin r, g l = prefixDeg β (j.1 - 1) - 1 := by
    have hsum_all : ∑ l : Fin r, g l + ∑ l ∈ tailSetGe j, bumpExp β j l = κ := by
      rw [tailSetGe, Finset.sum_filter, ← Finset.sum_add_distrib]; simpa only [hsplit_pt] using α.2
    have hann := ann_deg_eq β hj1 hpre; omega
  let γ : HomogeneousIndex r (prefixDeg β (j.1 - 1) - 1) := ⟨g, hg_sum⟩
  have hprod : symmTupleProd v α = symmTensorCast (ann_deg_eq β hj1 hpre)
      (symmMul (symmTupleProd v γ) (partialTupleProd (tailSetGe j) (bumpExp β j) v)) := by
    apply ext_symmToAlgebra
    rw [symmToAlgLinear_symmTupleProd, symmToAlgLinear_symmTensorCast, symmToAlgLinear_symmMul,
      symmToAlgLinear_symmTupleProd, symmToAlgLinear_partialTupleProd, tailSetGe,
      Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hpow : (if j ≤ l then SymmetricAlgebra.ι ℝ V (v l) ^ bumpExp β j l else 1) =
        SymmetricAlgebra.ι ℝ V (v l) ^ (if j ≤ l then bumpExp β j l else 0) := by split_ifs <;> simp
    rw [hpow, ← pow_add, hsplit_pt l]
  have hann_zero : annMap K β hj1 hpre v ℓ = 0 := congrFun (LinearMap.mem_ker.mp hker) ⟨j, hj_gt⟩
  simpa only [annMap, contractRight_apply, hprod, LinearMap.zero_apply] using
    LinearMap.congr_fun hann_zero (symmTupleProd v γ)
section FiniteDimensionalV
variable [FiniteDimensional ℝ V]
private lemma isPolynomialMap_annMap {j : Fin r} (hj : 1 ≤ j.1)
    (hpre : 1 ≤ prefixDeg β (j.1 - 1)) : IsPolynomialMap (annMap (V := V) K β hj hpre) :=
  (LinearMap.isPolynomialMap (contractRight K (ann_deg_eq β hj hpre))).comp
    (isPolynomialMap_partialTupleProd (tailSetGe j) (bumpExp β j))
private lemma isPolynomialMap_stageEvalMap (k : ℕ) :
    IsPolynomialMap (stageEvalMap (V := V) K β k) :=
  (LinearMap.isPolynomialMap (contractRight K (stage_deg_eq β k))).comp
    (isPolynomialMap_partialTupleProd (tailSetGt k) β.1)
private lemma isPolynomialMap_stageAnnMap (i₀ : Fin r) (hS₀ : 1 ≤ prefixDeg β i₀.1)
    (k : ℕ) (hik : i₀.1 ≤ k) : IsPolynomialMap (stageAnnMap (V := V) K β i₀ hS₀ k hik) := by
  let L : (∀ j : {j : Fin r // k < j.1}, QuotDual K →ₗ[ℝ] SymmDual V (prefixDeg β (j.1.1 - 1) - 1))
      →ₗ[ℝ] (QuotDual K →ₗ[ℝ] ∀ j : {j : Fin r // k < j.1},
        SymmDual V (prefixDeg β (j.1.1 - 1) - 1)) :=
    { toFun := LinearMap.pi, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  exact (LinearMap.isPolynomialMap L).comp
    (IsPolynomialMap.pi fun _ ↦ isPolynomialMap_annMap K β _ _)
omit [FiniteDimensional ℝ V] in
private lemma finrank_stage_last_eq (hr : 1 ≤ r) (i₀ : Fin r) (hS₀ : 1 ≤ prefixDeg β i₀.1)
    (v : Fin r → V) : Module.finrank ℝ (LinearMap.range ((stageEvalMap K β (r - 1) v).comp
      (LinearMap.ker (stageAnnMap K β i₀ hS₀ (r - 1) (by have := i₀.2; omega) v)).subtype)) =
      subspaceCodim K := by
  have hi₀_lt : i₀.1 < r := i₀.2
  have hker_top : LinearMap.ker (stageAnnMap K β i₀ hS₀ (r - 1) (by omega) v) = ⊤ := by
    rw [eq_top_iff]; intro ℓ _; rw [LinearMap.mem_ker]; ext ⟨j, hj⟩; have := j.2; omega
  have hinj : Function.Injective (stageEvalMap K β (r - 1) v) := fun ℓ₁ ℓ₂ h ↦ LinearMap.ext
    fun q ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective K q
      have hemp : tailSetGt (r := r) (r - 1) = ∅ := by
        ext l; simp only [tailSetGt, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]; have := l.2; omega
      have hz : symmTensorCast (stage_deg_eq β (r - 1))
          (symmMul (symmTensorCast (prefixDeg_last hr β).symm z)
            (partialTupleProd (tailSetGt (r - 1)) β.1 v)) = z := by
        apply ext_symmToAlgebra
        rw [symmToAlgLinear_symmTensorCast, symmToAlgLinear_symmMul, symmToAlgLinear_symmTensorCast,
          symmToAlgLinear_partialTupleProd, hemp, Finset.prod_empty, mul_one]
      have hev := LinearMap.congr_fun h (symmTensorCast (prefixDeg_last hr β).symm z)
      change ℓ₁ (K.mkQ z) = ℓ₂ (K.mkQ z)
      simpa only [stageEvalMap, contractRight_apply, hz] using hev
  have hrng : LinearMap.range ((stageEvalMap K β (r - 1) v).comp
      (LinearMap.ker (stageAnnMap K β i₀ hS₀ (r - 1) (by omega) v)).subtype) =
      LinearMap.range (stageEvalMap K β (r - 1) v) := by
    rw [hker_top, LinearMap.range_comp_of_range_eq_top _ (Submodule.range_subtype ⊤)]
  rw [hrng, LinearMap.finrank_range_of_inj hinj, finrank_dual_quotient_eq_subspaceCodim]
private lemma holdsGenericallyOn_stage_rank_gt (hV : 1 ≤ Module.finrank ℝ V) (hr : 1 ≤ r)
    (hκ : 1 ≤ κ) {X : Fin r → Set V} (hX_irr : IsIrreducibleVariety (Set.univ.pi X))
    {i₀ : Fin r} (hX_nd : ∀ j : Fin r, i₀ < j → IsNonDegenerateConicVariety (β.1 j) (X j))
    (hcodim :
      r * (κ - 1).factorial * Nat.choose (Module.finrank ℝ V + κ - 2) (κ - 1) ≤ subspaceCodim K)
    (hS₀ : 1 ≤ prefixDeg β i₀.1) :
    ∀ (d k : ℕ), k + d = r - 1 → ∀ (hik : i₀.1 ≤ k), HoldsGenericallyOn (Set.univ.pi X) fun v ↦
      iteratedRankBound (Module.finrank ℝ V) β i₀.1 k < Module.finrank ℝ (LinearMap.range
        ((stageEvalMap K β k v).comp (LinearMap.ker (stageAnnMap K β i₀ hS₀ k hik v)).subtype))
  | 0, k, hkd, _ => by
      obtain rfl : k = r - 1 := by omega
      let _ : TopologicalSpace (Fin r → V) := Module.zariskiTopology ℝ (Fin r → V)
      rw [holdsGenericallyOn_iff]; refine ⟨Set.univ, isOpen_univ, dense_univ, fun v _ ↦ ?_⟩
      rw [finrank_stage_last_eq K β hr i₀ hS₀ v]
      exact lt_of_lt_of_le (iteratedRankBound_last_lt hV hr hκ β i₀ hS₀) hcodim
  | d + 1, k, hkd, hik => by
      have hk : k + 1 < r := by omega
      have ih := holdsGenericallyOn_stage_rank_gt hV hr hκ hX_irr hX_nd hcodim hS₀
        d (k + 1) (by omega) (Nat.le_succ_of_le hik)
      obtain ⟨O_max, hO_max, hne_max, _, hgen⟩ := holdsGenericallyOn_restrictedRank_gt hX_irr
        (isPolynomialMap_stageAnnMap K β i₀ hS₀ k hik) (isPolynomialMap_stageEvalMap K β k)
        (iteratedRankBound (Module.finrank ℝ V) β i₀.1 k)
      apply hgen; let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
      let _ : TopologicalSpace (Fin r → V) := Module.zariskiTopology ℝ (Fin r → V)
      obtain ⟨v₀, ⟨hv₀X, hv₀_max⟩, hgt_ih⟩ := ih.exists_mem_inter_open hX_irr hO_max hne_max
      let j : Fin r := ⟨k + 1, hk⟩
      have hXj : IsNonDegenerateConicVariety (β.1 j) (X j) :=
        hX_nd j (by change i₀.1 < k + 1; omega)
      have hU_open : IsOpen ((fun x : V ↦ Function.update v₀ j x) ⁻¹' O_max) :=
        hO_max.preimage (isPolynomialMap_update v₀ j).continuous_zariski
      have hU_dense := dense_zariski_subtype_of_nonempty_inter hXj.isIrreducibleVariety hU_open
        ⟨v₀ j, hv₀X j trivial,
          show Function.update v₀ j (v₀ j) ∈ O_max by rwa [Function.update_eq_self]⟩
      obtain ⟨xm, hxm_mem, hxm_span⟩ := exists_fin_mem_span_eq_top
        (span_pureSymmTensor_inter_eq_top_of_dense hXj hU_dense)
      by_contra! hall_le
      let U_sub := LinearMap.ker (stageAnnMap K β i₀ hS₀ (k + 1) (Nat.le_succ_of_le hik) v₀)
      let θ_big := (stageEvalMap K β (k + 1) v₀).comp U_sub.subtype
      let φ : Fin (Module.finrank ℝ (SymmTensor V (β.1 j))) →
          (U_sub →ₗ[ℝ] SymmDual V (prefixDeg β k)) :=
        fun m ↦ (stageEvalMap K β k (Function.update v₀ j (xm m))).comp U_sub.subtype
      have hker_le : (⨅ m, LinearMap.ker (φ m)) ≤ LinearMap.ker θ_big := fun u hu ↦ by
        rw [Submodule.mem_iInf] at hu; rw [LinearMap.mem_ker]
        have hspan_prod : Submodule.span ℝ (Set.image2
            (fun (z : SymmTensor V (prefixDeg β k)) (w : SymmTensor V (β.1 j)) ↦ symmMul z w)
            Set.univ (Set.range fun m ↦ pureSymmTensor (β.1 j) (xm m))) = ⊤ :=
          span_image2_symmMul_eq_top (by simp) hxm_span
        let Lf : SymmTensor V (prefixDeg β k + β.1 j) →ₗ[ℝ] ℝ :=
          (stageEvalMap K β (k + 1) v₀ u.1).comp
            (symmTensorCast (prefixDeg_succ β hk).symm).toLinearMap
        have hLf0 : Lf = 0 := LinearMap.ext_on hspan_prod <| by
          rintro _ ⟨z, _, _, ⟨m, rfl⟩, rfl⟩
          have hm0 := LinearMap.congr_fun (LinearMap.mem_ker.mp (hu m)) z
          have hstep := stageEvalMap_step K β hk (Function.update v₀ j (xm m)) u.1 z
          rw [stageEvalMap_update_of_le K β (k + 1) v₀ (le_refl (k + 1)) (xm m),
            Function.update_self] at hstep; exact hstep.symm.trans hm0
        ext y
        simpa [θ_big, Lf] using LinearMap.congr_fun hLf0 (symmTensorCast (prefixDeg_succ β hk) y)
      have hSk : 1 ≤ prefixDeg β k := le_trans hS₀ (prefixDeg_mono β hik)
      have hD_eq : Module.finrank ℝ (SymmDual V (prefixDeg β (j.1 - 1) - 1)) =
          Nat.choose (Module.finrank ℝ V + prefixDeg β k - 2) (prefixDeg β k - 1) := by
        rw [Subspace.dual_finrank_eq, show j.1 - 1 = k by simp [j],
          finrank_symmTensor hV (prefixDeg β k - 1)]; congr 1; omega
      have hφ_le (m : Fin (Module.finrank ℝ (SymmTensor V (β.1 j)))) :
          Module.finrank ℝ (LinearMap.range (φ m)) ≤
            iteratedRankBound (Module.finrank ℝ V) β i₀.1 k +
              Nat.choose (Module.finrank ℝ V + prefixDeg β k - 2) (prefixDeg β k - 1) := by
        let vm := Function.update v₀ j (xm m)
        have hvm_mem : vm ∈ Set.univ.pi X ∩ O_max := ⟨fun i _ ↦ by
          by_cases hij : i = j
          · subst hij; simpa [vm] using (hxm_mem m).1
          · simpa [vm, Function.update_of_ne hij] using hv₀X i trivial, (hxm_mem m).2⟩
        have hdrop := finrank_range_le_add_of_ker_inf U_sub (stageEvalMap K β k vm)
          (annMap K β (j := j) (Nat.succ_pos k) (by simpa [j] using hSk) vm)
        rw [← ker_stageAnnMap_step K β i₀ hS₀ hik hk v₀ (xm m), hD_eq] at hdrop
        exact le_trans hdrop (Nat.add_le_add_right (hall_le vm hvm_mem) _)
      have htot_le : Module.finrank ℝ (LinearMap.range θ_big) ≤
          iteratedRankBound (Module.finrank ℝ V) β i₀.1 (k + 1) := by
        calc Module.finrank ℝ (LinearMap.range θ_big)
          _ ≤ ∑ m, Module.finrank ℝ (LinearMap.range (φ m)) :=
              finrank_range_le_sum_of_iInf_ker_le θ_big φ hker_le
          _ ≤ ∑ _m : Fin (Module.finrank ℝ (SymmTensor V (β.1 j))),
                (iteratedRankBound (Module.finrank ℝ V) β i₀.1 k +
                  Nat.choose (Module.finrank ℝ V + prefixDeg β k - 2) (prefixDeg β k - 1)) :=
              Finset.sum_le_sum fun m _ ↦ hφ_le m
          _ = iteratedRankBound (Module.finrank ℝ V) β i₀.1 (k + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                finrank_symmTensor hV (β.1 j), iteratedRankBound_succ _ β hik hk]
      dsimp only [θ_big, U_sub] at htot_le; omega
private lemma holdsGenericallyOn_exists_dual_isolating (hV : 1 ≤ Module.finrank ℝ V)
    (hκ : 1 ≤ κ) (hr : 1 ≤ r) {s : ℕ} {X : Fin r → Set V}
    (hX_lt : ∀ i : Fin r, i.1 < s → IsNonDegenerateConicVariety (κ - 1) (X i))
    (hX_ge : ∀ i : Fin r, s ≤ i.1 → IsNonDegenerateConicVariety κ (X i))
    (hcodim :
      r * (κ - 1).factorial * Nat.choose (Module.finrank ℝ V + κ - 2) (κ - 1) ≤ subspaceCodim K)
    (hβ : β ∉ pureDiagonalIndices r κ s) :
    HoldsGenericallyOn (Set.univ.pi X) fun v : Fin r → V ↦ ∃ ℓ : QuotDual K,
      (∀ α : HomogeneousIndex r κ, colexKey β < colexKey α → ℓ (K.mkQ (symmTupleProd v α)) = 0) ∧
        ℓ (K.mkQ (symmTupleProd v β)) ≠ 0 := by
  have hX_irr : IsIrreducibleVariety (Set.univ.pi X) := IsIrreducibleVariety.pi fun i ↦
    if hi : i.1 < s then (hX_lt i hi).isIrreducibleVariety
    else (hX_ge i (not_lt.mp hi)).isIrreducibleVariety
  let supp : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ 1 ≤ β.1 i
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨i, _, hi⟩ := exists_mem_ge_one_of_sum_pos (by have := β.2; omega : 1 ≤ ∑ i, β.1 i)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin r := supp.min' hsupp_ne
  have hi₀_pos : 1 ≤ β.1 i₀ := (Finset.mem_filter.mp (Finset.min'_mem supp hsupp_ne)).2
  have hi₀_zero (i : Fin r) (hi : i < i₀) : β.1 i = 0 := by
    have hnot : i ∉ supp := fun hm ↦ not_le_of_gt hi (Finset.min'_le supp i hm)
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
  have hpre_i₀ : prefixDeg β i₀.1 = β.1 i₀ := by
    rw [prefixDeg, Finset.sum_eq_single i₀]
    · exact fun i hi hii₀ ↦ hi₀_zero i (lt_of_le_of_ne (Finset.mem_filter.mp hi).2 hii₀)
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, le_rfl⟩))
  have hS₀ : 1 ≤ prefixDeg β i₀.1 := hpre_i₀ ▸ hi₀_pos
  have hX_nd (j : Fin r) (hj : i₀ < j) : IsNonDegenerateConicVariety (β.1 j) (X j) := by
    have := Finset.add_le_sum (f := β.1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i₀) (Finset.mem_univ j) hj.ne
    have hbj : β.1 j ≤ κ - 1 := by have := β.2; omega
    exact if hjs : j.1 < s then (hX_lt j hjs).mono hV hbj
      else (hX_ge j (not_lt.mp hjs)).mono hV (hbj.trans (Nat.sub_le κ 1))
  have hXi₀_nd : IsNonDegenerateConicVariety (β.1 i₀) (X i₀) := by
    have hle_κ : β.1 i₀ ≤ κ := by
      have := Finset.single_le_sum (f := β.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      have := β.2; omega
    by_cases hi₀s : i₀.1 < s
    · refine (hX_lt i₀ hi₀s).mono hV ?_; by_contra hge
      have hbi₀_eq : β.1 i₀ = κ := by omega
      exact hβ ⟨i₀, hi₀s, (eq_of_le_of_sum_eq (fun j ↦ by
        by_cases hj : j = i₀ <;> [subst hj; skip] <;> simp [Pi.single_eq_of_ne, *])
        (by simp [β.2])).symm⟩
    · exact (hX_ge i₀ (not_lt.mp hi₀s)).mono hV hle_κ
  have hi₀_lt : i₀.1 < r := i₀.2
  have hstage0 := holdsGenericallyOn_stage_rank_gt K β hV hr hκ hX_irr hX_nd hcodim hS₀
    (r - 1 - i₀.1) i₀.1 (by omega) (le_refl i₀.1)
  rw [iteratedRankBound_eq_zero_of_le _ β (le_refl i₀.1)] at hstage0
  let evalQ : SymmTensor V κ →ₗ[ℝ] (QuotDual K →ₗ[ℝ] ℝ) :=
    { toFun := fun z ↦
        { toFun := fun ℓ ↦ ℓ (K.mkQ z), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_add' := fun _ _ ↦ by ext; simp [map_add], map_smul' := fun _ _ ↦ by ext; simp [map_smul] }
  let Θ_top : (Fin r → V) → (QuotDual K →ₗ[ℝ] ℝ) := fun v ↦ evalQ (symmTupleProd v β)
  obtain ⟨O_max, hO_max, hne_max, hinv_max, hgen_top⟩ := holdsGenericallyOn_restrictedRank_gt
    hX_irr (isPolynomialMap_stageAnnMap K β i₀ hS₀ i₀.1 (le_refl i₀.1))
    ((LinearMap.isPolynomialMap evalQ).comp (isPolynomialMap_symmTupleProd β)) 0
  have hpos_top : HoldsGenericallyOn (Set.univ.pi X) fun v : Fin r → V ↦
      0 < Module.finrank ℝ (LinearMap.range ((Θ_top v).comp
        (LinearMap.ker (stageAnnMap K β i₀ hS₀ i₀.1 (le_refl i₀.1) v)).subtype)) := by
    apply hgen_top
    obtain ⟨v₀, ⟨hv₀X, hv₀_max⟩, hpos_0⟩ := hstage0.exists_mem_inter_open hX_irr hO_max hne_max
    obtain ⟨⟨ℓ₀, hℓ₀_ker⟩, hℓ₀_ne⟩ := exists_apply_ne_zero_of_finrank_range_pos hpos_0
    have hspan_i₀ := span_pureSymmTensor_eq_top_of_isNonDegenerateConicVariety hXi₀_nd
    obtain ⟨x₀, hx₀X, hx₀_ne⟩ : ∃ x₀ ∈ X i₀, stageEvalMap K β i₀.1 v₀ ℓ₀
        (symmTensorCast hpre_i₀.symm (pureSymmTensor (β.1 i₀) x₀)) ≠ 0 := by
      by_contra! hall; apply hℓ₀_ne
      let L₀ := (stageEvalMap K β i₀.1 v₀ ℓ₀).comp (symmTensorCast hpre_i₀.symm).toLinearMap
      have hL₀ : L₀ = 0 := LinearMap.ext_on hspan_i₀ <| by rintro _ ⟨x, hx, rfl⟩; exact hall x hx
      ext z; simpa [L₀] using LinearMap.congr_fun hL₀ (symmTensorCast hpre_i₀ z)
    let v₁ := Function.update v₀ i₀ x₀
    have hv₁X : v₁ ∈ Set.univ.pi X := fun i _ ↦ by
      by_cases hii₀ : i = i₀
      · subst hii₀; simpa [v₁] using hx₀X
      · simpa [v₁, Function.update_of_ne hii₀] using hv₀X i trivial
    have hΨ_eq : stageAnnMap K β i₀ hS₀ i₀.1 (le_refl i₀.1) v₁ =
        stageAnnMap K β i₀ hS₀ i₀.1 (le_refl i₀.1) v₀ := by
      ext ℓ ⟨j, hj⟩ y; have hji₀ : i₀ < j := hj
      rw [stageAnnMap, stageAnnMap, LinearMap.pi_apply, LinearMap.pi_apply,
        annMap_update_of_lt K β _ _ v₀ hji₀ x₀]
    refine ⟨v₁, ⟨hv₁X, (hinv_max v₁ v₀ hΨ_eq).mpr hv₀_max⟩, ?_⟩; by_contra hle0
    have hrng_bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hle0)
    have hev0 : Θ_top v₁ ℓ₀ = 0 :=
      LinearMap.congr_fun (LinearMap.range_eq_bot.mp hrng_bot) ⟨ℓ₀, hΨ_eq.symm ▸ hℓ₀_ker⟩
    have hid := stageEvalMap_zero_pureSymmTensor K β hi₀_zero hpre_i₀ v₁ ℓ₀
    rw [stageEvalMap_update_of_le K β i₀.1 v₀ (le_refl i₀.1) x₀] at hid
    simp only [v₁, Function.update_self] at hid; exact hx₀_ne (hid.trans hev0)
  refine hpos_top.mono fun v _ hrk_pos ↦ ?_
  obtain ⟨⟨ℓ, hℓ_ker⟩, hℓ_ne⟩ := exists_apply_ne_zero_of_finrank_range_pos hrk_pos
  exact ⟨ℓ, fun α hlt ↦ ann_symmTupleProd_of_colexKey_lt K β hi₀_zero hS₀ hℓ_ker hlt, hℓ_ne⟩
end FiniteDimensionalV
end FixedBetaAlgebra
end ColexDualIsolation
/-! ### Main generic mixed-term avoidance theorem and symmetric-square specializations -/
section MainTheoremAndCorollaries
private lemma symmTupleProd_eq_zero_of_finrank_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hV0 : Module.finrank ℝ V = 0) {r κ : ℕ} (hκ : 1 ≤ κ)
    (v : Fin r → V) (α : HomogeneousIndex r κ) : symmTupleProd v α = 0 := by
  obtain ⟨i, _, hi_pos⟩ := exists_mem_ge_one_of_sum_pos (by have := α.2; omega : 1 ≤ ∑ i, α.1 i)
  apply ext_symmToAlgebra; rw [symmToAlgLinear_symmTupleProd, map_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [finrank_zero_iff_forall_zero.mp hV0 (v i), map_zero, zero_pow (by omega)]
private lemma span_inf_eq_bot_of_colex_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r κ : ℕ} (K : Submodule ℝ (SymmTensor V κ)) (I : Finset (HomogeneousIndex r κ)) (v : Fin r → V)
    (h_iso : ∀ β ∈ I, ∃ ℓ : Module.Dual ℝ (SymmTensor V κ ⧸ K),
      (∀ α : HomogeneousIndex r κ, colexKey β < colexKey α →
        ℓ (K.mkQ (symmTupleProd v α)) = 0) ∧ ℓ (K.mkQ (symmTupleProd v β)) ≠ 0) :
    Submodule.span ℝ (symmTupleProd v '' (I : Set (HomogeneousIndex r κ))) ⊓ K = ⊥ := by
  rw [eq_bot_iff]; intro y hy; obtain ⟨hy_span, hy_K⟩ := Submodule.mem_inf.mp hy
  rw [Submodule.mem_bot]; rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hy_span
  obtain ⟨c, hy_eq⟩ := hy_span
  let nz : Finset (HomogeneousIndex r κ) := I.filter fun α ↦ c α ≠ 0
  by_cases hnz : nz.Nonempty
  · let keys : Finset (Lex (Fin r → ℕ)) := nz.image colexKey
    obtain ⟨β, hβ_nz, hβ_key⟩ := Finset.mem_image.mp (Finset.min'_mem keys (hnz.image colexKey))
    have hβ_I : β ∈ I := (Finset.mem_filter.mp hβ_nz).1
    have hcβ_ne : c β ≠ 0 := (Finset.mem_filter.mp hβ_nz).2
    obtain ⟨ℓ, hℓ_gt, hℓ_ne⟩ := h_iso β hβ_I
    have hmk0 : K.mkQ y = 0 :=
      (Submodule.mkQ_apply K y).trans ((Submodule.Quotient.mk_eq_zero K).mpr hy_K)
    have hy_zero : ℓ (K.mkQ y) = 0 := by rw [hmk0, map_zero]
    rw [← hy_eq, map_sum, map_sum] at hy_zero
    have hsum_single : (∑ α ∈ I, ℓ (K.mkQ (c α • symmTupleProd v α))) =
        c β * ℓ (K.mkQ (symmTupleProd v β)) := by
      rw [Finset.sum_eq_single β]
      · rw [map_smul, map_smul, smul_eq_mul]
      · intro α hαI hαβ
        by_cases hcα : c α = 0
        · rw [hcα, zero_smul, map_zero, map_zero]
        · have hle_key : colexKey β ≤ colexKey α := hβ_key ▸
            Finset.min'_le keys (colexKey α) (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hαI, hcα⟩))
          have hlt_key : colexKey β < colexKey α :=
            lt_of_le_of_ne hle_key (fun heq ↦ hαβ (colexKey_injective heq).symm)
          rw [map_smul, map_smul, smul_eq_mul, hℓ_gt α hlt_key, mul_zero]
      · exact fun hnot ↦ False.elim (hnot hβ_I)
    rw [hsum_single] at hy_zero; exact False.elim ((mul_ne_zero hcβ_ne hℓ_ne) hy_zero)
  · rw [Finset.not_nonempty_iff_eq_empty] at hnz; rw [← hy_eq]
    refine Finset.sum_eq_zero fun α hαI ↦ ?_; have hnot : α ∉ nz := hnz ▸ Finset.notMem_empty α
    simp only [nz, Finset.mem_filter, hαI, true_and, not_not] at hnot; simp [hnot]
/-- **Generic mixed-term avoidance**: let $\mathcal{V}$ be a finite-dimensional $\mathbb{R}$-vector
space, $\kappa, r \ge 1$, $s \in \mathbb{N}$,
$\mathcal{K} \subseteq \mathcal{S}^\kappa(\mathcal{V})$ a linear subspace, and
$\mathcal{X}_1, \dots, \mathcal{X}_r \subseteq \mathcal{V}$ conic varieties such that
$\mathcal{X}_i$ is non-degenerate of order $\kappa - 1$ for $i < s$ and of order $\kappa$ for
$i \ge s$. If
$\mathrm{codim}(\mathcal{K}) \ge r (\kappa - 1)! \binom{\dim \mathcal{V} + \kappa - 2}{\kappa - 1}$,
then generically on $\mathcal{X}_1 \times \cdots \times \mathcal{X}_r$,
$\mathrm{span}\{v^{\vee \alpha} \mid \alpha \in \mathbb{N}_\kappa^r \setminus \Delta_s\} \cap
\mathcal{K} = \{0\}$. -/
theorem generic_mixed_term_avoidance {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {κ r s : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    {K : Submodule ℝ (SymmTensor V κ)} {X : Fin r → Set V}
    (hX_lt : ∀ i : Fin r, i.1 < s → IsNonDegenerateConicVariety (κ - 1) (X i))
    (hX_ge : ∀ i : Fin r, s ≤ i.1 → IsNonDegenerateConicVariety κ (X i))
    (hcodim :
      r * (κ - 1).factorial * Nat.choose (Module.finrank ℝ V + κ - 2) (κ - 1) ≤ subspaceCodim K) :
    HoldsGenericallyOn (Set.univ.pi X) (fun v : Fin r → V ↦
      Submodule.span ℝ (symmTupleProd v '' (pureDiagonalIndices r κ s)ᶜ) ⊓ K = ⊥) := by
  by_cases hV0 : Module.finrank ℝ V = 0
  · let _ : TopologicalSpace (Fin r → V) := Module.zariskiTopology ℝ (Fin r → V)
    rw [holdsGenericallyOn_iff]; refine ⟨Set.univ, isOpen_univ, dense_univ, fun v _ ↦ ?_⟩
    have hspan_bot : Submodule.span ℝ (symmTupleProd v '' (pureDiagonalIndices r κ s)ᶜ) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨α, _, rfl⟩
      exact symmTupleProd_eq_zero_of_finrank_zero hV0 hκ v α
    rw [hspan_bot, bot_inf_eq]
  · have hV : 1 ≤ Module.finrank ℝ V := Nat.pos_of_ne_zero hV0
    have hX_irr : IsIrreducibleVariety (Set.univ.pi X) := IsIrreducibleVariety.pi fun i ↦
      if hi : i.1 < s then (hX_lt i hi).isIrreducibleVariety
      else (hX_ge i (not_lt.mp hi)).isIrreducibleVariety
    classical
    let I_fin : Finset (HomogeneousIndex r κ) :=
      Finset.univ.filter fun α ↦ α ∉ pureDiagonalIndices r κ s
    have hall := HoldsGenericallyOn.forall_finset I_fin hX_irr fun β hβ ↦
      holdsGenericallyOn_exists_dual_isolating K β hV hκ hr hX_lt hX_ge hcodim
        (Finset.mem_filter.mp hβ).2
    refine hall.mono fun v _ hv ↦ ?_
    have hset : (I_fin : Set (HomogeneousIndex r κ)) = (pureDiagonalIndices r κ s)ᶜ := by
      ext α; simp [I_fin]
    rw [← hset]; exact span_inf_eq_bot_of_colex_dual K I_fin v hv
/-- Explicit-$N$ and $s \in [1, r]$ form of `generic_mixed_term_avoidance` matching the exact
indexing conventions of the source theorem statement. -/
theorem generic_mixed_term_avoidance_of_finrank_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {N κ r s : ℕ} (hN : Module.finrank ℝ V = N) (hκ : 1 ≤ κ)
    (hs : s ∈ Set.Icc 1 r) {K : Submodule ℝ (SymmTensor V κ)} {X : Fin r → Set V}
    (hX_lt : ∀ i : Fin r, i.1 < s → IsNonDegenerateConicVariety (κ - 1) (X i))
    (hX_ge : ∀ i : Fin r, s ≤ i.1 → IsNonDegenerateConicVariety κ (X i))
    (hcodim : r * (κ - 1).factorial * Nat.choose (N + κ - 2) (κ - 1) ≤ subspaceCodim K) :
    HoldsGenericallyOn (Set.univ.pi X) (fun v : Fin r → V ↦
      Submodule.span ℝ (symmTupleProd v '' (pureDiagonalIndices r κ s)ᶜ) ⊓ K = ⊥) := by
  subst hN; exact generic_mixed_term_avoidance hκ (hs.1.trans hs.2) hX_lt hX_ge hcodim
/-- Symmetric-square specialization ($\kappa = 2$, $s = r$) of `generic_mixed_term_avoidance`:
for order-1 non-degenerate conic varieties $\mathcal{X}_1, \dots, \mathcal{X}_s \subseteq
\mathcal{V}$ and a subspace $\mathcal{K} \subseteq \mathcal{S}^2(\mathcal{V})$ with
$\mathrm{codim}(\mathcal{K}) \ge s \dim \mathcal{V}$, generically chosen
$(v_1, \dots, v_s) \in \mathcal{X}_1 \times \cdots \times \mathcal{X}_s$ satisfy
$\mathrm{span}\{v_i \vee v_j \mid i < j\} \cap \mathcal{K} = \{0\}$. -/
theorem generic_symmSquareProd_avoidance {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {s : ℕ} (hs : 1 ≤ s) {K : Submodule ℝ (SymmTensor V 2)}
    {X : Fin s → Set V} (hX : ∀ i : Fin s, IsNonDegenerateConicVariety 1 (X i))
    (hcodim : s * Module.finrank ℝ V ≤ subspaceCodim K) :
    HoldsGenericallyOn (Set.univ.pi X) (fun v : Fin s → V ↦
      Submodule.span ℝ {z | ∃ i j : Fin s, i < j ∧ z = symmSquareProd (v i) (v j)} ⊓ K = ⊥) := by
  have hcodim' : s * (2 - 1).factorial * Nat.choose (Module.finrank ℝ V + 2 - 2) (2 - 1) ≤
      subspaceCodim K := by simpa using hcodim
  have hgen := generic_mixed_term_avoidance (κ := 2) (r := s) (s := s) (by omega) hs
    (fun i _ ↦ hX i) (fun i hi ↦ False.elim (by have := i.2; omega)) hcodim'
  refine hgen.mono fun v _ hv ↦ ?_
  rwa [image_symmTupleProd_compl_pureDiagonalIndices_two] at hv
/-- Rank-one symmetric tensor variety specialization of `generic_symmSquareProd_avoidance`:
for $1 \le d$, $1 \le s$, and $\mathcal{K} \subseteq \mathcal{S}^2(\mathcal{S}^d(\mathbb{R}^{n+1}))$
with $\mathrm{codim}(\mathcal{K}) \ge s \binom{n + d}{d}$, generically chosen tuples in
$(\mathcal{X}_{\mathrm{sep}}^\vee)^{\times s}$ satisfy
$\mathrm{span}\{v_i \vee v_j \mid i < j\} \cap \mathcal{K} = \{0\}$. -/
theorem generic_symmRankOne_pair_avoidance {n d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    {K : Submodule ℝ (SymmTensor (SymmTensor (Fin (n + 1) → ℝ) d) 2)}
    (hcodim : s * Nat.choose (n + d) d ≤ subspaceCodim K) :
    HoldsGenericallyOn (Set.univ.pi fun _ : Fin s ↦ symmRankOneVariety (Fin (n + 1) → ℝ) d)
      (fun v : Fin s → SymmTensor (Fin (n + 1) → ℝ) d ↦
        Submodule.span ℝ {z | ∃ i j : Fin s, i < j ∧ z = symmSquareProd (v i) (v j)} ⊓ K = ⊥) := by
  refine generic_symmSquareProd_avoidance hs
    (fun _ ↦ isNonDegenerateConicVariety_one_symmRankOneVariety (Fin (n + 1) → ℝ) hd) ?_
  rwa [finrank_symmTensor_fin_succ]
end MainTheoremAndCorollaries
end Papers.arxiv_2605_06854
