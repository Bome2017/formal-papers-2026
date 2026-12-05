module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Garnier, Julien Lavauzelle, Jade
   Nardi, Ilaria Zappatore, "New perspectives for code locality in the rank metric",
   arXiv:2607.24295 (v1), https://arxiv.org/abs/2607.24295. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Papers.arxiv_2607_24295.InformationSpacesAndMRD
public import Papers.arxiv_2607_24295.OreAndGabidulin
import Mathlib.LinearAlgebra.Dimension.Domain

/-!
# Gabidulin Locality, Good Ore Polynomials, and Local Puncturing of Tamo--Barg Codes

Rank locality and helper spaces of Gabidulin codes, spread-partition disjointness, kernel and
submodule structure of good Ore polynomials, vanishing of intermediate Ore coefficients when
`2 * (r + 1) ≤ dim_F U`, and parameters and local Gabidulin puncturing of Tamo--Barg codes
(`arXiv:2607.24295v1`, Subsections 6.1 lines 1523--1524 and 6.2 lines 1531--1577 `\label{thm:TB}`).
-/
public section
namespace Papers.arxiv_2607_24295
open Module Polynomial TauCeti
section GoodOreAndTamoBarg
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
/-! ### Rank locality and helper spaces of Gabidulin codes -/
private lemma finrank_gabidulinCode_div [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hkU : k ≤ finrank F U) : finrank F (gabidulinCode U k) / finrank F K = k := by
  rw [finrank_gabidulinCode hkU, Nat.mul_div_right k (Module.finrank_pos (R := F) (M := K))]
/-- Every `k`-subspace `S ≤ U` is an information space for `gabidulinCode U k`. -/
theorem isInformationSpace_gabidulinCode [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hk : 1 ≤ k) (hkU : k ≤ finrank F U) {S : Submodule F U} (hS : finrank F S = k) :
    IsInformationSpace (gabidulinCode U k) S :=
  isInformationSpace_of_isMRDCode (isMRDCode_gabidulinCode hk hkU) (Submodule.finrank_le U)
    (hS.trans (finrank_gabidulinCode_div hkU).symm)
/-- Every `k`-subspace `S ≤ U` avoiding `u` is a helper space for `u` in `gabidulinCode U k`. -/
theorem isHelperSpace_gabidulinCode [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hk : 1 ≤ k) (hkU : k ≤ finrank F U) {u : U} {S : Submodule F U} (hS : finrank F S = k)
    (hu : u ∉ S) : IsHelperSpace (gabidulinCode U k) u S :=
  (isInformationSpace_gabidulinCode hk hkU hS).isHelperSpace hu
/-- When `k < dim_F U`, `gabidulinCode U k` is a proper subspace of `U →ₗ[F] K`. -/
theorem gabidulinCode_ne_top [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hkU : k < finrank F U) : gabidulinCode U k ≠ ⊤ := fun htop ↦ by
  have hdim := finrank_gabidulinCode hkU.le; rw [htop, finrank_top, finrank_hom, mul_comm] at hdim
  exact hkU.ne (Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := F) (M := K)) hdim.symm)
/-- For `1 ≤ k < dim_F U`, `gabidulinCode U k` is `k`-rank LRC with uniform local subspaces. -/
theorem isRankLRC_gabidulinCode [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hk : 1 ≤ k) (hkU : k < finrank F U) :
    IsRankLRC (gabidulinCode U k) k ∧ HasUniformLocalSubspaces (gabidulinCode U k) k := by
  have h := cor_mrd_locality (isMRDCode_gabidulinCode hk hkU.le) (Submodule.finrank_le U)
    (gabidulinCode_ne_top hkU); rwa [finrank_gabidulinCode_div hkU.le] at h
/-! ### Spread-partition disjointness and projective spread correspondence -/
private lemma card_filter_mem_ne_zero [FiniteDimensional F K] [Fintype K] [DecidableEq K]
    (W : Submodule F K) [DecidablePred (· ∈ W)] :
    (Finset.univ.filter fun x : K ↦ x ∈ W ∧ x ≠ 0).card = Fintype.card F ^ finrank F W - 1 := by
  classical
  have := Module.finite_of_finite F (M := W); let _ : Fintype W := Fintype.ofFinite W
  rw [Finset.card_bij (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2.1⟩ : W))
      (fun _ hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hx).2.2
        (congrArg Subtype.val h), Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, fun h ↦
        (Finset.mem_erase.mp hw).1 (Subtype.ext h : w = 0)⟩, rfl⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Module.card_eq_pow_finrank (K := F) (V := W)]
/-- A covering family `𝓤 : ι → Submodule F K` of `(r + 1)`-subspaces of `U` with cardinality
`(q^(dim U) - 1) / (q^(r + 1) - 1)` is pairwise disjoint and partitions `U \ {0}`. -/
theorem pairwise_disjoint_of_spread_family [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    {U : Submodule F K} {r : ℕ} {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hle : ∀ i, 𝓤 i ≤ U) (hdim : ∀ i, finrank F (𝓤 i) = r + 1) (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) :
    Pairwise (fun i j ↦ Disjoint (𝓤 i) (𝓤 j)) ∧ ∀ u ∈ U, u ≠ 0 → ∃! i : ι, u ∈ 𝓤 i := by
  classical
  have := Module.finite_of_finite F (M := K); let _ : Fintype K := Fintype.ofFinite K
  let A : ι → Finset K := fun i ↦ Finset.univ.filter fun x : K ↦ x ∈ 𝓤 i ∧ x ≠ 0
  have hbiU : Finset.univ.biUnion A = Finset.univ.filter fun x : K ↦ x ∈ U ∧ x ≠ 0 := by
    ext x; simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, hx, h0⟩ ↦ ⟨hle i hx, h0⟩, fun ⟨hU, h0⟩ ↦ let ⟨i, hi⟩ := hcov x hU; ⟨i, hi, h0⟩⟩
  have hsum : (Finset.univ.biUnion A).card = ∑ i : ι, (A i).card := by
    rw [hbiU, card_filter_mem_ne_zero U, Finset.sum_congr rfl fun i _ ↦
      (card_filter_mem_ne_zero (𝓤 i)).trans (by rw [hdim i]),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard]
  have hpair : Pairwise fun i j ↦ Disjoint (𝓤 i) (𝓤 j) := fun i j hij ↦
    Submodule.disjoint_def.mpr fun x hxi hxj ↦ by_contra fun hx0 ↦ by
      have hsp : Finset.univ.biUnion A = A i ∪ (Finset.univ.erase i).biUnion A := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i), Finset.biUnion_insert]
      have hx_in : x ∈ A i ∩ (Finset.univ.erase i).biUnion A := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi, hx0⟩, Finset.mem_biUnion.mpr ⟨j,
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj, hx0⟩⟩⟩
      have := Finset.one_le_card.mpr ⟨x, hx_in⟩
      have hu := Finset.card_union_add_card_inter (A i) ((Finset.univ.erase i).biUnion A)
      have := Finset.card_biUnion_le (s := Finset.univ.erase i) (t := A)
      have := Finset.add_sum_erase Finset.univ (fun k ↦ (A k).card) (Finset.mem_univ i)
      rw [← hsp, hsum] at hu; omega
  refine ⟨hpair, fun u huU hu0 ↦ ?_⟩; obtain ⟨i, hi⟩ := hcov u huU
  exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ hu0 (Submodule.disjoint_def.mp (hpair hji) u hj hi)⟩
omit [Fintype F] in private lemma range_inclusion_eq_comap {U W : Submodule F K} (hWU : W ≤ U) :
    LinearMap.range (Submodule.inclusion hWU) = W.comap U.subtype := by
  ext ⟨x, hxU⟩; exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hxW ↦ ⟨⟨x, hxW⟩, rfl⟩⟩
omit [Fintype F] in private lemma finrank_comap_subtype_eq
    {U W : Submodule F K} (hWU : W ≤ U) : finrank F (W.comap U.subtype) = finrank F W := by
  rw [← range_inclusion_eq_comap hWU]
  exact LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)
/-- Pulling back `𝓤 : ι → Submodule F K` to `Submodule F U` gives a projective spread. -/
theorem isSpread_range_comap_of_spread_family [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    {U : Submodule F K} {r : ℕ} {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hle : ∀ i, 𝓤 i ≤ U) (hdim : ∀ i, finrank F (𝓤 i) = r + 1) (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) :
    Projectivization.IsSpread (r + 1) (Set.range fun i : ι ↦ (𝓤 i).comap U.subtype) := by
  obtain ⟨hpair, _⟩ := pairwise_disjoint_of_spread_family hcard hle hdim hcov
  refine ⟨⟨fun _ ⟨i, hi⟩ ↦ hi ▸ (finrank_comap_subtype_eq (hle i)).trans (hdim i), ?_⟩,
    fun u _ ↦ let ⟨i, hi⟩ := hcov u.1 u.2; ⟨_, ⟨i, rfl⟩, hi⟩⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact Submodule.disjoint_def.mpr fun u hui huj ↦ Subtype.ext <|
    Submodule.disjoint_def.mp (hpair fun h ↦ hne (congrArg (fun k ↦ (𝓤 k).comap U.subtype) h))
      u.1 hui huj
/-! ### Kernel, submodule, and quotient polynomial of good Ore polynomials -/
private lemma leading_coeff_ne_zero_of_qDeg {g : OrePoly F K} {d : ℕ} (hd : 1 ≤ d)
    (hg : qDeg g = d) : g ≠ 0 ∧ OreExtension.coeff g d ≠ 0 := by
  have hne : g ≠ 0 := by rintro rfl; simp only [qDeg_zero] at hg; omega
  have hlc : g.leadingCoeff ≠ 0 := mt OreExtension.leadingCoeff_eq_zero.mp hne
  rw [OreExtension.leadingCoeff_def, ← qDeg_def, hg] at hlc; exact ⟨hne, hlc⟩
private lemma qDeg_sub_C {g : OrePoly F K} {d : ℕ} (hd : 1 ≤ d) (hg : qDeg g = d) (lam : K) :
    qDeg (g - OreExtension.C lam) = d ∧ g - OreExtension.C lam ≠ 0 := by
  have hle : qDeg (g - OreExtension.C lam) ≤ d := by
    rw [sub_eq_add_neg]; exact (qDeg_add_le g (-OreExtension.C lam)).trans
      (max_le hg.le (by rw [qDeg_neg, qDeg_C]; omega))
  have hc : OreExtension.coeff (g - OreExtension.C lam) d ≠ 0 := by
    rw [OreExtension.coeff_sub, OreExtension.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
    exact (leading_coeff_ne_zero_of_qDeg hd hg).2
  refine ⟨le_antisymm hle ?_, fun h0 ↦ hc (by simp [h0])⟩
  rw [qDeg_def (F := F) (K := K)]; exact OreExtension.le_natDegree_of_ne_zero hc
/-- If `g` of `q`-degree `d ≥ 1` acts as `lam` on `W` (`dim W = d`), `W = ker(g - C lam)`. -/
theorem eq_ker_of_good_orePoly [FiniteDimensional F K] {W : Submodule F K} {d : ℕ} (hd : 1 ≤ d)
    (hW : finrank F W = d) {g : OrePoly F K} (hg : qDeg g = d) {lam : K}
    (hgood : ∀ u ∈ W, oreEvalEnd g u = lam * u) :
    LinearMap.ker (oreEvalEnd (g - OreExtension.C lam)) = W ∧
      {x : K | oreEvalEnd g x = lam * x} = (W : Set K) := by
  obtain ⟨hdeg, hne⟩ := qDeg_sub_C hd hg lam
  have hle : W ≤ LinearMap.ker (oreEvalEnd (g - OreExtension.C lam)) := fun u hu ↦ by
    rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, oreEvalEnd_C_apply, hgood u hu, sub_self]
  have heq : W = LinearMap.ker (oreEvalEnd (g - OreExtension.C lam)) :=
    Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (hW ▸ Submodule.finrank_mono hle)
      (((finrank_ker_oreEvalEnd_le_qDeg hne).trans hdeg.le).trans hW.symm.le))
  refine ⟨heq.symm, ?_⟩; ext x; rw [Set.mem_ofPred_eq, SetLike.mem_coe, heq, LinearMap.mem_ker,
    map_sub, LinearMap.sub_apply, oreEvalEnd_C_apply, sub_eq_zero]
/-- On disjoint `d`-subspaces (`1 ≤ d`), `g` of `q`-degree `d` has distinct eigenvalues. -/
theorem eigenvalue_ne_of_good_orePoly_of_disjoint [FiniteDimensional F K] {W₁ W₂ : Submodule F K}
    {d : ℕ} (hd : 1 ≤ d) (hdisj : Disjoint W₁ W₂) (hW₁ : finrank F W₁ = d)
    (hW₂ : finrank F W₂ = d) {g : OrePoly F K} (hg : qDeg g = d) {lam₁ lam₂ : K}
    (h₁ : ∀ u ∈ W₁, oreEvalEnd g u = lam₁ * u) (h₂ : ∀ u ∈ W₂, oreEvalEnd g u = lam₂ * u) :
    lam₁ ≠ lam₂ := by
  rintro rfl; have hWW := (eq_ker_of_good_orePoly hd hW₁ hg h₁).1.symm.trans
    (eq_ker_of_good_orePoly hd hW₂ hg h₂).1
  rw [show W₁ = ⊥ by simpa [hWW] using hdisj.eq_bot, finrank_bot] at hW₁; omega
/-- The `K`-submodule of `OrePoly F K` of Ore polynomials acting as scalars on each `𝓤 i`. -/
def goodOrePolySubmodule {ι : Type*} (𝓤 : ι → Submodule F K) : Submodule K (OrePoly F K) where
  carrier := {g : OrePoly F K | ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u}
  zero_mem' _ := ⟨0, fun u _ ↦ by simp⟩
  add_mem' {g₁ g₂} hg₁ hg₂ i := let ⟨l₁, h₁⟩ := hg₁ i; let ⟨l₂, h₂⟩ := hg₂ i
    ⟨l₁ + l₂, fun u hu ↦ by rw [map_add, LinearMap.add_apply, h₁ u hu, h₂ u hu, add_mul]⟩
  smul_mem' c {g} hg i := let ⟨l, h⟩ := hg i
    ⟨c * l, fun u hu ↦ by rw [oreEvalEnd_smul_apply, h u hu, mul_assoc]⟩
@[simp] theorem mem_goodOrePolySubmodule_iff {ι : Type*} {𝓤 : ι → Submodule F K} {g : OrePoly F K} :
    g ∈ goodOrePolySubmodule 𝓤 ↔ ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u := by rfl
/-- The classical quotient polynomial `g(X) / X = ∑_s g_s X^{q^s - 1} ∈ K[X]`. -/
noncomputable def oreQuotByX (g : OrePoly F K) : K[X] := ∑ s ∈ g.toFinsupp.support,
  Polynomial.C (OreExtension.coeff g s) * Polynomial.X ^ (Fintype.card F ^ s - 1)
theorem oreQuotByX_def (g : OrePoly F K) : oreQuotByX g = ∑ s ∈ g.toFinsupp.support,
    Polynomial.C (OreExtension.coeff g s) * Polynomial.X ^ (Fintype.card F ^ s - 1) := by rfl
@[simp] theorem X_mul_oreQuotByX (g : OrePoly F K) :
    Polynomial.X * oreQuotByX g = oreToLinearizedPoly g := by
  rw [oreQuotByX_def, oreToLinearizedPoly_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl
    fun s _ ↦ by rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow s _
      Fintype.card_pos)]
/-- Every `q`-linearized polynomial `oreToLinearizedPoly g` is divisible by `X` in `K[X]`. -/
theorem X_dvd_oreToLinearizedPoly (g : OrePoly F K) : Polynomial.X ∣ oreToLinearizedPoly g :=
  ⟨oreQuotByX g, (X_mul_oreQuotByX g).symm⟩
/-- For a nonzero Ore polynomial `g`, `oreQuotByX g` has degree `|F|^{qDeg g} - 1`. -/
theorem natDegree_oreQuotByX {g : OrePoly F K} (hg : g ≠ 0) :
    (oreQuotByX g).natDegree = Fintype.card F ^ qDeg g - 1 := by
  have hQ0 : oreQuotByX g ≠ 0 := fun h0 ↦
    oreToLinearizedPoly_eq_zero_iff.not.mpr hg (by rw [← X_mul_oreQuotByX, h0, mul_zero])
  have hdeg := congrArg Polynomial.natDegree (X_mul_oreQuotByX g)
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hQ0, Polynomial.natDegree_X,
    natDegree_oreToLinearizedPoly hg] at hdeg; omega
/-- If `g` acts on `W` as `lam`, then `(oreQuotByX g).eval u = lam` for `0 ≠ u ∈ W`. -/
theorem eval_oreQuotByX_eq_of_good {W : Submodule F K} {g : OrePoly F K} {lam : K}
    (hgood : ∀ u ∈ W, oreEvalEnd g u = lam * u) {u : K} (huW : u ∈ W) (hu0 : u ≠ 0) :
    (oreQuotByX g).eval u = lam := by
  have hev := congrArg (Polynomial.eval u) (X_mul_oreQuotByX g)
  rw [Polynomial.eval_mul, Polynomial.eval_X, eval_oreToLinearizedPoly, hgood u huW,
    mul_comm lam u] at hev; exact mul_left_cancel₀ hu0 hev
/-! ### Vanishing of intermediate Ore coefficients of good Ore polynomials -/
private lemma oreToLinearizedPoly_eq_sum_range {f : OrePoly F K} {N : ℕ} (hf : qDeg f ≤ N) :
    oreToLinearizedPoly f = ∑ m ∈ Finset.range (N + 1),
      Polynomial.C (OreExtension.coeff f m) * Polynomial.X ^ (Fintype.card F ^ m) := by
  rw [oreToLinearizedPoly_eq_sum]; refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((OreExtension.le_natDegree_of_ne_zero ((OreExtension.coeff_def f m).symm ▸
      Finsupp.mem_support_iff.mp hm)).trans (qDeg_def f ▸ hf)))) fun m _ hm ↦ ?_
  simp [(OreExtension.coeff_def f m).symm ▸ Finsupp.notMem_support_iff.mp hm]
private lemma eq_subspacePolynomial_of_monic_eval_zero [FiniteDimensional F K] (U : Submodule F K)
    {R : K[X]} (hmonic : R.Monic) (hdeg : R.natDegree = Fintype.card F ^ finrank F U)
    (heval : ∀ u ∈ U, R.eval u = 0) : R = U.subspacePolynomial := by
  classical
  by_contra hne; have hsub_ne : R - U.subspacePolynomial ≠ 0 := sub_ne_zero.mpr hne
  have := Module.finite_of_finite F (M := U); let _ : Fintype U := Fintype.ofFinite U
  set N := Fintype.card F ^ finrank F U; have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ Fintype.card_pos
  have hdeg_U : U.subspacePolynomial.natDegree = N := by
    rw [Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card]
  have hsub_deg : (R - U.subspacePolynomial).natDegree ≤ N - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [Polynomial.coeff_sub]; rcases eq_or_lt_of_le (show N ≤ m by omega) with rfl | hgt
      · rw [show R.coeff N = 1 from hdeg ▸ hmonic.leadingCoeff, show U.subspacePolynomial.coeff N =
          1 from hdeg_U ▸ (Submodule.monic_subspacePolynomial U).leadingCoeff, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_U ▸ hgt), sub_zero]
  have hS_sub : (Finset.univ : Finset U).image Subtype.val ⊆
      (R - U.subspacePolynomial).roots.toFinset := fun x hx ↦ by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, heval u.1 u.2, (Submodule.eval_subspacePolynomial_eq_zero_iff U).mpr u.2,
      sub_zero]
  have := (Module.card_eq_pow_finrank (K := F) (V := U)).symm.le.trans <|
    (Finset.card_image_of_injective _ Subtype.val_injective).symm.le.trans <|
      (Finset.card_le_card hS_sub).trans <| (Multiset.toFinset_card_le _).trans <|
        (Polynomial.card_roots' _).trans hsub_deg
  omega
private lemma prod_X_pow_add_sub_degree_and_coeff {ι : Type*} {D e₀ : ℕ} (heD : e₀ < D)
    {H : ι → K[X]} (s : Finset ι) (hdeg : ∀ i ∈ s, (H i).natDegree ≤ e₀) {d₀ : K}
    (hcoeff : ∀ i ∈ s, (H i).coeff e₀ = d₀) :
    ((∏ i ∈ s, (X ^ D + H i)) - X ^ (s.card * D)).natDegree ≤ (s.card - 1) * D + e₀ ∧
      (1 ≤ s.card → ((∏ i ∈ s, (X ^ D + H i)) - X ^ (s.card * D)).coeff
        ((s.card - 1) * D + e₀) = (s.card : K) * d₀) := by
  classical induction s using Finset.induction with | empty => simp | insert a s has ih =>
    obtain ⟨hih_d, hih_c⟩ := ih (fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hcoeff i (Finset.mem_insert_of_mem hi))
    have ha_d := hdeg a (Finset.mem_insert_self a s)
    have ha_c := hcoeff a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    rcases eq_or_ne s.card 0 with hs0 | hs_pos
    · have := Finset.card_eq_zero.mp hs0; subst this; simp [ha_d, ha_c]
    · have hk1 : 1 ≤ s.card := Nat.pos_of_ne_zero hs_pos; set k := s.card
      set Δ : K[X] := (∏ i ∈ s, (X ^ D + H i)) - X ^ (k * D)
      have hexp : (X ^ D + H a) * (X ^ (k * D) + Δ) - X ^ ((k + 1) * D) =
          X ^ D * Δ + H a * X ^ (k * D) + H a * Δ := by
        rw [Nat.add_mul, one_mul, add_comm (k * D) D, pow_add]; ring
      rw [show ∏ i ∈ s, (X ^ D + H i) = X ^ (k * D) + Δ by simp [Δ], hexp, Nat.add_sub_cancel]
      have hkD : D + ((k - 1) * D + e₀) = k * D + e₀ := by nlinarith [Nat.sub_add_cancel hk1]
      have ht1 : (X ^ D * Δ).natDegree ≤ k * D + e₀ :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_pow]; omega)
      have ht2 : (H a * X ^ (k * D)).natDegree ≤ k * D + e₀ :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_pow]; omega)
      have ht3 : (H a * Δ).natDegree < k * D + e₀ := Polynomial.natDegree_mul_le.trans_lt (by omega)
      refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le ht1 ht2)) ht3.le), fun _ ↦ ?_⟩
      have hc1 : (X ^ D * Δ).coeff (k * D + e₀) = (k : K) * d₀ := by
        rw [← hkD, add_comm D, Polynomial.coeff_X_pow_mul, hih_c hk1]
      have hc2 : (H a * X ^ (k * D)).coeff (k * D + e₀) = d₀ := by
        rw [mul_comm, add_comm (k * D) e₀, Polynomial.coeff_X_pow_mul, ha_c]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt ht3,
        add_zero, hc1, hc2, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
private lemma natCast_spread_card_eq_one {t q r n : ℕ} (hq : 1 < q) (hdvd : (r + 1) ∣ n)
    (hn : 1 ≤ n) (hcard : t * (q ^ (r + 1) - 1) = q ^ n - 1) (hqK : (q : K) = 0) :
    (t : K) = 1 := by
  rcases hdvd with ⟨m', hm'⟩
  have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm'; omega
  set Q := q ^ (r + 1); have hQ : 1 < Q := one_lt_pow₀ hq (by omega)
  have hgeom : (∑ j ∈ Finset.range m', Q ^ j) * (Q - 1) = Q ^ m' - 1 := by
    clear hm' hm'_pos hcard hn; induction m' with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      have := Nat.one_le_pow m Q hQ.le; have := Nat.le_mul_of_pos_right (Q ^ m) hQ.le
      have : Q ^ m * (Q - 1) = Q ^ m * Q - Q ^ m := by rw [Nat.mul_sub, mul_one]
      omega
  rw [← pow_mul, ← hm'] at hgeom; obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le' hm'_pos
  rw [Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hQ) (hcard.trans hgeom.symm),
    Finset.sum_range_succ', pow_zero, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Nat.cast_pow, Nat.cast_pow, hqK, zero_pow (by omega), zero_pow (by omega)], zero_add]
/-- For a spread cover `𝓤` of `U` with `2*(r+1) ≤ dim_F U`, good Ore `g` has vanishing
intermediate coefficients `coeff g s = 0` (`1 ≤ s ≤ r`). -/
theorem coeff_eq_zero_of_good_orePoly [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    {U : Submodule F K} {r : ℕ} (hr : 1 ≤ r) (hdvd : (r + 1) ∣ finrank F U)
    (h2r : 2 * (r + 1) ≤ finrank F U) {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K} (hg_deg : qDeg g = r + 1)
    (hgood : ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u)
    {s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r) : OreExtension.coeff g s = 0 := by
  classical
  set q := Fintype.card F; set n := finrank F U; have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨-, hc_ne⟩ := leading_coeff_ne_zero_of_qDeg (by omega) hg_deg
  set c : K := OreExtension.coeff g (r + 1); set gm : OrePoly F K := c⁻¹ • g
  set d : ℕ → K := fun m ↦ OreExtension.coeff gm m
  have hd_top : d (r + 1) = 1 := by simp [d, gm, OreExtension.coeff_smul, c, inv_mul_cancel₀ hc_ne]
  choose lam hlam using hgood; set a : ι → K := fun i ↦ d 0 - c⁻¹ * lam i; set D := q ^ (r + 1) - 1
  have hD_pos : 1 ≤ D := by have := one_lt_pow₀ hq (by omega : r + 1 ≠ 0); omega
  let L : K[X] := ∑ m ∈ Finset.Icc 1 r, C (d m) * X ^ (q ^ m - 1)
  let H : ι → K[X] := fun i ↦ L + C (a i)
  have hFactor : ∀ i : ι, oreToLinearizedPoly gm - C (c⁻¹ * lam i) * X = X * (X ^ D + H i) := by
    intro i; have hsp : Finset.range (r + 1 + 1) = insert 0 (insert (r + 1) (Finset.Icc 1 r)) :=
      by ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [oreToLinearizedPoly_eq_sum_range ((qDeg_smul_le c⁻¹ g).trans hg_deg.le), hsp,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hmulL : X * L = ∑ m ∈ Finset.Icc 1 r, C (d m) * X ^ (q ^ m) := by
      dsimp only [L]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m q (by omega))]
    have hmulD : (X : K[X]) * X ^ D = X ^ (q ^ (r + 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow (r + 1) q (by omega))]
    change C (d 0) * X ^ q ^ 0 + (C (d (r + 1)) * X ^ q ^ (r + 1) + ∑ m ∈ Finset.Icc 1 r,
      C (d m) * X ^ q ^ m) - C (c⁻¹ * lam i) * X = X * (X ^ D + (L + C (a i)))
    rw [pow_zero, pow_one, hd_top, map_one, one_mul, mul_add, mul_add, hmulD, hmulL]
    dsimp only [a]; rw [map_sub]; ring
  have hH_deg_lt : ∀ i : ι, (H i).degree < (X ^ D : K[X]).degree := fun i ↦ by
    rw [Polynomial.degree_X_pow]; refine (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe D)).mpr
        fun m hm ↦ ?_)) (Polynomial.degree_C_le.trans_lt (by exact_mod_cast hD_pos)))
    have := (Finset.mem_Icc.mp hm).2; have hlt : q ^ m - 1 < D := by
      have := Nat.pow_lt_pow_right hq (show m < r + 1 by omega)
      have := Nat.one_le_pow m q hq.le; omega
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hlt)
  have hFi_monic : ∀ i : ι, (X ^ D + H i).Monic := fun i ↦ (monic_X_pow D).add_of_left (hH_deg_lt i)
  let P : K[X] := ∏ i : ι, (X ^ D + H i); let R : K[X] := X * P
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hFi_monic i
  have hR_deg : R.natDegree = q ^ n := by
    have := Nat.one_le_pow n q hq.le; have hP_deg : P.natDegree = q ^ n - 1 := by
      dsimp only [P]; rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ hFi_monic i,
        Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.natDegree_add_eq_left_of_degree_lt
          (hH_deg_lt i), Polynomial.natDegree_X_pow], Finset.sum_const, Finset.card_univ,
        smul_eq_mul, hcard]
    dsimp only [R]; rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hP_monic.ne_zero,
      Polynomial.natDegree_X, hP_deg]; omega
  have hR_eq : R = U.subspacePolynomial := by
    refine eq_subspacePolynomial_of_monic_eval_zero U (Polynomial.monic_X.mul hP_monic) hR_deg ?_
    intro u huU; by_cases hu0 : u = 0; · subst hu0; simp [R]
    · obtain ⟨i₀, hi₀⟩ := hcov u huU; have hev0 : (X * (X ^ D + H i₀)).eval u = 0 := by
        rw [← hFactor i₀, Polynomial.eval_sub, eval_oreToLinearizedPoly, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, oreEvalEnd_smul_apply, hlam i₀ u hi₀, mul_assoc,
          sub_self]
      rw [Polynomial.eval_mul, Polynomial.eval_X] at hev0; dsimp only [R, P]
      rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i₀) ((mul_eq_zero.mp hev0).resolve_left hu0), mul_zero]
  suffices hds : d s = 0 by
    dsimp only [d, gm] at hds; rw [OreExtension.coeff_smul, smul_eq_mul] at hds
    exact (mul_eq_zero.mp hds).resolve_left (inv_ne_zero hc_ne)
  by_contra hds_ne; let nz : Finset ℕ := (Finset.Icc 1 r).filter fun m ↦ d m ≠ 0
  have hnz_ne : nz.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsr⟩, hds_ne⟩⟩
  set s₀ := nz.max' hnz_ne; obtain ⟨hs₀_Icc, hds₀_ne⟩ := Finset.mem_filter.mp (nz.max'_mem hnz_ne)
  obtain ⟨hs₀1, hs₀r⟩ := Finset.mem_Icc.mp hs₀_Icc
  have hd_above : ∀ m ∈ Finset.Icc 1 r, s₀ < m → d m = 0 := fun m hm hgt ↦
    by_contra fun hdm ↦ hgt.not_ge (Finset.le_max' nz m (Finset.mem_filter.mpr ⟨hm, hdm⟩))
  set e₀ := q ^ s₀ - 1
  have he₀_pos : 1 ≤ e₀ := by have := one_lt_pow₀ hq (by omega : s₀ ≠ 0); omega
  have he₀_lt_D : e₀ < D := by have := Nat.pow_lt_pow_right hq (by omega : s₀ < r + 1); omega
  have hH_natDeg : ∀ i ∈ (Finset.univ : Finset ι), (H i).natDegree ≤ e₀ := fun i _ ↦
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      dsimp only [H, L]; rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr
        (by omega), add_zero, Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun m hm ↦ ?_
      by_cases hms : m ≤ s₀
      · have := Nat.pow_le_pow_right hq.le hms; rw [Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
      · rw [hd_above m hm (by omega), map_zero, zero_mul, Polynomial.coeff_zero]
  have hH_coeff : ∀ i ∈ (Finset.univ : Finset ι), (H i).coeff e₀ = d s₀ := fun i _ ↦ by
    dsimp only [H, L]; rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr
      (by omega), add_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single s₀]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, e₀]
    · intro m _ hne_m; have hne_pow : e₀ ≠ q ^ m - 1 := fun heq ↦ by
        have := Nat.one_le_pow m q hq.le
        exact hne_m (Nat.pow_right_injective hq (by omega : q ^ s₀ = q ^ m)).symm
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_pow), mul_zero]
    · exact fun hnot ↦ absurd hs₀_Icc hnot
  set t := Fintype.card ι; have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 ↦ by
    have := one_lt_pow₀ hq (by omega : n ≠ 0); rw [ht0, zero_mul] at hcard; omega
  have htD : (t - 1) * D = q ^ n - q ^ (r + 1) := by
    have h1 : (t - 1) * D + D = q ^ n - 1 := by nlinarith [Nat.sub_add_cancel ht_pos]
    have := Nat.one_le_pow (r + 1) q hq.le
    have := Nat.pow_le_pow_right hq.le (by omega : r + 1 ≤ n); omega
  have hP_coeff : P.coeff ((t - 1) * D + e₀) = d s₀ := by
    have h := (prod_X_pow_add_sub_degree_and_coeff he₀_lt_D (Finset.univ : Finset ι) hH_natDeg
      hH_coeff).2 (by simpa using ht_pos)
    have hlt_top : (t - 1) * D + e₀ < t * D := by nlinarith [Nat.sub_add_cancel ht_pos]
    have hqK : (q : K) = 0 := by
      rw [← map_natCast (algebraMap F K), FiniteField.cast_card_eq_zero, map_zero]
    rw [Finset.card_univ] at h; rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hlt_top.ne), sub_zero,
      natCast_spread_card_eq_one hq hdvd (by omega) hcard hqK, one_mul] at h; exact h
  set M := (t - 1) * D + e₀ + 1; have hqlin := Submodule.isQLinearized_subspacePolynomial U
  rw [← hR_eq, Nat.card_eq_fintype_card] at hqlin
  obtain ⟨e, heM⟩ := hqlin M (by dsimp only [R, M]; rwa [Polynomial.coeff_X_mul, hP_coeff])
  have hM_val : M = q ^ n - q ^ (r + 1) + q ^ s₀ := by
    have := Nat.one_le_pow s₀ q hq.le
    change (t - 1) * D + (q ^ s₀ - 1) + 1 = q ^ n - q ^ (r + 1) + q ^ s₀; rw [htD]; omega
  have hM_lt : M < q ^ n := by
    have := Nat.pow_lt_pow_right hq (by omega : s₀ < r + 1)
    have := Nat.pow_le_pow_right hq.le (by omega : r + 1 ≤ n); omega
  have hM_gt : q ^ (n - 1) < M := by
    have := Nat.pow_le_pow_right hq.le (by omega : r + 1 ≤ n - 1)
    have := Nat.mul_le_mul_right (q ^ (n - 1)) (by omega : 2 ≤ q)
    rw [← pow_succ', show n - 1 + 1 = n by omega] at this
    have := Nat.one_le_pow s₀ q hq.le; omega
  rcases le_or_gt e (n - 1) with he_le | he_gt
  · exact absurd (heM ▸ hM_gt) (Nat.not_lt.mpr (Nat.pow_le_pow_right hq.le he_le))
  · exact absurd (heM ▸ hM_lt) (Nat.not_lt.mpr (Nat.pow_le_pow_right hq.le (by omega)))
/-- Under `coeff_eq_zero_of_good_orePoly`, `g = monomial (r+1) g_{r+1} + monomial 0 g_0`. -/
theorem eq_add_monomial_of_good_orePoly [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    {U : Submodule F K} {r : ℕ} (hr : 1 ≤ r) (hdvd : (r + 1) ∣ finrank F U)
    (h2r : 2 * (r + 1) ≤ finrank F U) {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K} (hg_deg : qDeg g = r + 1)
    (hgood : ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u) :
    g = OreExtension.monomial (r + 1) (OreExtension.coeff g (r + 1)) +
      OreExtension.monomial 0 (OreExtension.coeff g 0) := by
  ext m; change OreExtension.coeff g m = OreExtension.coeff _ m
  rw [OreExtension.coeff_add, OreExtension.coeff_monomial, OreExtension.coeff_monomial]
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  · rcases eq_or_ne m (r + 1) with rfl | hmr; · simp
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
      rcases lt_or_gt_of_ne hmr with hlt | hgt
      · exact coeff_eq_zero_of_good_orePoly hr hdvd h2r hcard hcov hg_deg hgood (by omega)
          (by omega)
      · exact OreExtension.coeff_eq_zero_of_natDegree_lt (by rw [← qDeg_def, hg_deg]; exact hgt)
/-- Under `2 * (r + 1) ≤ dim_F U` and `(r + 1) ∣ dim_F U`, `g ^ j` is scalar on each `𝓤 i`. -/
theorem exists_pow_scalar_on_spread [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    {U : Submodule F K} {r : ℕ} (hr : 1 ≤ r) (hdvd : (r + 1) ∣ finrank F U)
    (h2r : 2 * (r + 1) ≤ finrank F U) {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K} (hg_deg : qDeg g = r + 1)
    (hgood : ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u) (i : ι) (j : ℕ) :
    ∃ μ : K, ∀ u ∈ 𝓤 i, oreEvalEnd (g ^ j) u = μ * u := by
  have hg_bin := eq_add_monomial_of_good_orePoly hr hdvd h2r hcard hcov hg_deg hgood
  set c₁ := OreExtension.coeff g (r + 1); set c₀ := OreExtension.coeff g 0
  obtain ⟨-, hc₁_ne⟩ := leading_coeff_ne_zero_of_qDeg (by omega) hg_deg
  have hev : ∀ x : K, oreEvalEnd g x = c₁ * x ^ (Fintype.card F ^ (r + 1)) + c₀ * x :=
    fun x ↦ by conv_lhs => rw [hg_bin]; simp [oreEvalEnd_monomial_apply]
  obtain ⟨lam, hlam⟩ := hgood i; set b : K := c₁⁻¹ * (lam - c₀)
  have hu_pow : ∀ u ∈ 𝓤 i, u ^ (Fintype.card F ^ (r + 1)) = b * u := fun u hu ↦ by
    have hsub : c₁ * u ^ (Fintype.card F ^ (r + 1)) = (lam - c₀) * u := by
      linear_combination (hev u).symm.trans (hlam u hu)
    rw [show u ^ (Fintype.card F ^ (r + 1)) = c₁⁻¹ * (c₁ * u ^ (Fintype.card F ^ (r + 1))) by
      rw [← mul_assoc, inv_mul_cancel₀ hc₁_ne, one_mul], hsub]; ring
  induction j with | zero => exact ⟨1, fun u _ ↦ by simp⟩ | succ j ih =>
    obtain ⟨μ, hμ⟩ := ih; refine ⟨c₁ * μ ^ (Fintype.card F ^ (r + 1)) * b + c₀ * μ, fun u hu ↦ ?_⟩
    rw [pow_succ', oreEvalEnd_mul_apply, hμ u hu, hev, mul_pow, hu_pow u hu]; ring
/-! ### Tamo--Barg Ore-polynomial space dimension, degree bound, and code parameters -/
private lemma div_pos_of_dvd {r k : ℕ} (hk : 1 ≤ k) (hrk : r ∣ k) : 1 ≤ k / r :=
  Nat.div_pos (Nat.le_of_dvd hk hrk) (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hrk; omega)
private lemma qDeg_tamoBarg_term {g : OrePoly F K} {r : ℕ} (hg_deg : qDeg g = r + 1)
    {f : oreSubmoduleLt F K r} (hf : f ≠ 0) (j : ℕ) : (f : OrePoly F K) * g ^ j ≠ 0 ∧
      qDeg ((f : OrePoly F K) * g ^ j) = qDeg (f : OrePoly F K) + j * (r + 1) ∧
      qDeg (f : OrePoly F K) < r := by
  have hg_ne : g ≠ 0 := by rintro rfl; simp only [qDeg_zero] at hg_deg; omega
  have hf_ne : (f : OrePoly F K) ≠ 0 := fun h ↦ hf (Subtype.ext h)
  refine ⟨mul_ne_zero hf_ne (pow_ne_zero j hg_ne),
    by rw [qDeg_mul hf_ne (pow_ne_zero j hg_ne), qDeg_pow hg_ne, hg_deg],
    (mem_oreSubmoduleLt_iff.mp f.2).resolve_left hf_ne⟩
/-- For any `g : OrePoly F K` with `qDeg g = r + 1`, `tamoBargCoeffMap g r k` is injective. -/
theorem tamoBargCoeffMap_injective {g : OrePoly F K} {r : ℕ} (hg_deg : qDeg g = r + 1) (k : ℕ) :
    Function.Injective (tamoBargCoeffMap g r k) := by
  classical
  rw [injective_iff_map_eq_zero]; intro f hsum0; by_contra hf_ne
  have ⟨j₁, hj₁⟩ : ∃ j : Fin (k / r), f j ≠ 0 := by by_contra! h; exact hf_ne (funext h)
  let nz : Finset (Fin (k / r)) := Finset.univ.filter fun j ↦ f j ≠ 0
  have hnz_ne : nz.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩
  let j₀ := nz.max' hnz_ne; have hj₀_ne : f j₀ ≠ 0 := (Finset.mem_filter.mp (nz.max'_mem hnz_ne)).2
  obtain ⟨hterm_ne, hterm_deg, _⟩ := qDeg_tamoBarg_term hg_deg hj₀_ne (j₀ : ℕ)
  set D₀ := qDeg ((f j₀ : OrePoly F K) * g ^ (j₀ : ℕ))
  have hother_lt : ∀ j ∈ Finset.univ.erase j₀,
      OreExtension.coeff ((f j : OrePoly F K) * g ^ (j : ℕ)) D₀ = 0 := fun j hj ↦ by
    by_cases hfj : f j = 0; · simp [hfj]
    · have hj_lt : (j : ℕ) < (j₀ : ℕ) := lt_of_le_of_ne
        (Finset.le_max' nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩))
        (Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1)
      obtain ⟨_, hj_deg, _⟩ := qDeg_tamoBarg_term hg_deg hfj (j : ℕ)
      have hdeg_lt : qDeg ((f j : OrePoly F K) * g ^ (j : ℕ)) < D₀ := by
        have := Nat.mul_le_mul_right (r + 1) hj_lt; rw [hj_deg, hterm_deg]; nlinarith
      exact OreExtension.coeff_eq_zero_of_natDegree_lt
        (by rw [← qDeg_def (F := F) (K := K)]; exact hdeg_lt)
  have hc := congrArg (fun p ↦ OreExtension.coeff p D₀) hsum0
  rw [tamoBargCoeffMap_apply, OreExtension.finsetSum_coeff,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Finset.sum_eq_zero hother_lt, add_zero,
    OreExtension.coeff_zero, show D₀ = ((f j₀ : OrePoly F K) * g ^ (j₀ : ℕ)).natDegree from
      qDeg_def _, ← OreExtension.leadingCoeff_def] at hc
  exact hterm_ne (OreExtension.leadingCoeff_eq_zero.mp hc)
private lemma module_finite_oreSubmoduleLt (r : ℕ) : Module.Finite K (oreSubmoduleLt F K r) := by
  let φ : (Fin r → K) →ₗ[K] oreSubmoduleLt F K r :=
    { toFun := fun v ↦ ⟨∑ i : Fin r, OreExtension.monomial i.1 (v i),
        mem_oreSubmoduleLt_iff_coeff.mpr fun m hm ↦ by
          rw [OreExtension.finsetSum_coeff]; exact Finset.sum_eq_zero fun i _ ↦ by
            simp [OreExtension.coeff_monomial, show i.1 ≠ m by omega]⟩
      map_add' := fun u v ↦ by ext m; simp [Finset.sum_add_distrib, OreExtension.finsetSum_coeff]
      map_smul' := fun c v ↦ by ext m; simp [OreExtension.finsetSum_coeff, Finset.mul_sum] }
  refine Module.Finite.of_surjective φ fun ⟨f, hf⟩ ↦ ⟨fun i ↦ OreExtension.coeff f i.1, ?_⟩
  ext m; change OreExtension.coeff (∑ i : Fin r, OreExtension.monomial i.1
    (OreExtension.coeff f i.1)) m = OreExtension.coeff f m
  rw [OreExtension.finsetSum_coeff]; by_cases hm : m < r
  · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun i _ h ↦ by simp [OreExtension.coeff_monomial,
      show i.1 ≠ m from fun h' ↦ h (Fin.ext h')]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · rw [Finset.sum_eq_zero fun i _ ↦ by simp [OreExtension.coeff_monomial, show i.1 ≠ m by omega]]
    exact (mem_oreSubmoduleLt_iff_coeff.mp hf m (by omega)).symm
/-- When `qDeg g = r + 1` and `r ∣ k`, `tamoBargPolySpace g r k` has `K`-dimension `k`. -/
theorem finrank_tamoBargPolySpace {g : OrePoly F K} {r k : ℕ} (hg_deg : qDeg g = r + 1)
    (hrk : r ∣ k) : finrank K (tamoBargPolySpace g r k) = k := by
  have _ : Module.Finite K (oreSubmoduleLt F K r) := module_finite_oreSubmoduleLt r
  rw [tamoBargPolySpace_def, LinearMap.finrank_range_of_inj (tamoBargCoeffMap_injective hg_deg k),
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_oreSubmoduleLt, smul_eq_mul, Nat.div_mul_cancel hrk]
/-- Restricting scalars to `F`, `tamoBargPolySpace g r k` has `F`-dimension `finrank F K * k`. -/
theorem finrank_tamoBargPolySpace_restrictScalars {g : OrePoly F K}
    {r k : ℕ} (hg_deg : qDeg g = r + 1) (hrk : r ∣ k) :
    finrank F ((tamoBargPolySpace g r k).restrictScalars F) = finrank F K * k := by
  change finrank F (tamoBargPolySpace g r k) = finrank F K * k
  rw [← Module.IsTorsionFree.finrank_mul_finrank F K _, finrank_tamoBargPolySpace hg_deg hrk]
/-- Every nonzero `p ∈ tamoBargPolySpace g r k` satisfies `qDeg p ≤ k + k / r - 2`. -/
theorem qDeg_le_of_mem_tamoBargPolySpace {g : OrePoly F K} {r k : ℕ} (hg_deg : qDeg g = r + 1)
    (hrk : r ∣ k) {p : OrePoly F K} (hp : p ∈ tamoBargPolySpace g r k) (hp0 : p ≠ 0) :
    qDeg p ≤ k + k / r - 2 := by
  obtain ⟨f, rfl⟩ := mem_tamoBargPolySpace_iff.mp hp
  have hs_pos : 1 ≤ k / r := Nat.pos_of_ne_zero fun hz ↦ hp0 <| by
    have : IsEmpty (Fin (k / r)) := by rw [hz]; infer_instance
    simp
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hs_pos
  have hmul_eq : k / r * r = k := Nat.div_mul_cancel hrk
  suffices ∀ s : Finset (Fin (k / r)),
      qDeg (∑ j ∈ s, (f j : OrePoly F K) * g ^ (j : ℕ)) ≤ k + k / r - 2 from this Finset.univ
  intro s; induction s using Finset.induction with | empty => simp | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]; refine (qDeg_add_le _ _).trans (max_le ?_ ih)
    by_cases hfj : f j = 0; · simp [hfj]
    · obtain ⟨_, hdeg_j, hfj_lt⟩ := qDeg_tamoBarg_term hg_deg hfj (j : ℕ)
      have := Nat.mul_le_mul_right (r + 1) (show (j : ℕ) ≤ k / r - 1 by omega)
      have : (k / r - 1) * (r + 1) + (r + 1) = (k / r) * (r + 1) := by
        nlinarith [Nat.sub_add_cancel hs_pos]
      have : (k / r) * (r + 1) = k + k / r := by nlinarith [hmul_eq]
      omega
/-- When `qDeg g = r + 1`, `r ∣ k`, `k + k / r - 2 < dim_F U`, `finrank K (tamoBargCodeK) = k`. -/
theorem finrank_tamoBargCodeK [FiniteDimensional F K] {U : Submodule F K} {g : OrePoly F K}
    {r k : ℕ} (hg_deg : qDeg g = r + 1) (hrk : r ∣ k) (hδ : k + k / r - 2 < finrank F U) :
    finrank K (tamoBargCodeK U g r k) = k := by
  rw [tamoBargCodeK_def, finrank_qPolyCodeK hδ fun _ hp hp0 ↦ qDeg_le_of_mem_tamoBargPolySpace
    hg_deg hrk hp hp0, finrank_tamoBargPolySpace hg_deg hrk]
/-- When `qDeg g = r + 1`, `r ∣ k`, `k + k / r - 2 < dim_F U`, `finrank F` is `finrank F K * k`. -/
theorem finrank_tamoBargCode [FiniteDimensional F K] {U : Submodule F K} {g : OrePoly F K}
    {r k : ℕ} (hg_deg : qDeg g = r + 1) (hrk : r ∣ k) (hδ : k + k / r - 2 < finrank F U) :
    finrank F (tamoBargCode U g r k) = finrank F K * k := by
  rw [tamoBargCode_def, finrank_qPolyCode hδ fun _ hp hp0 ↦ qDeg_le_of_mem_tamoBargPolySpace
    hg_deg hrk hp hp0, finrank_tamoBargPolySpace_restrictScalars hg_deg hrk]
/-- Non-triviality `tamoBargCode U g r k ≠ ⊥` for `1 ≤ k`, `r ∣ k`, `qDeg g = r + 1`. -/
theorem tamoBargCode_ne_bot [FiniteDimensional F K] {U : Submodule F K} {g : OrePoly F K}
    {r k : ℕ} (hg_deg : qDeg g = r + 1) (hk : 1 ≤ k) (hrk : r ∣ k)
    (hδ : k + k / r - 2 < finrank F U) : tamoBargCode U g r k ≠ ⊥ := fun hbot ↦ by
  have hdim := finrank_tamoBargCode hg_deg hrk hδ; rw [hbot, finrank_bot] at hdim
  exact (Nat.mul_pos (Module.finrank_pos (R := F) (M := K)) (by omega)).ne' hdim.symm
/-- Minimum rank distance bound `dim_F U - k + 2 - k / r ≤ minRankDist (tamoBargCode U g r k)`. -/
theorem minRankDist_tamoBargCode_ge [FiniteDimensional F K] {U : Submodule F K} {g : OrePoly F K}
    {r k : ℕ} (hg_deg : qDeg g = r + 1) (hk : 1 ≤ k) (hrk : r ∣ k)
    (hδ : k + k / r - 2 < finrank F U) :
    finrank F U - k + 2 - k / r ≤ minRankDist (tamoBargCode U g r k) := by
  have hspace_ne : (tamoBargPolySpace g r k).restrictScalars F ≠ ⊥ := fun hbot ↦
    tamoBargCode_ne_bot hg_deg hk hrk hδ (by simp [tamoBargCode_def, qPolyCode_def, hbot])
  have hlow := sub_le_minRankDist_qPolyCode (U := U) (δ := k + k / r - 2) hδ
    (fun _ hp hp0 ↦ qDeg_le_of_mem_tamoBargPolySpace hg_deg hrk hp hp0) hspace_ne
  have := div_pos_of_dvd hk hrk; rw [← tamoBargCode_def] at hlow; omega
/-! ### Local Gabidulin puncturing and rank locality of Tamo--Barg codes -/
private lemma oreSubmoduleLt_le_tamoBargPolySpace (g : OrePoly F K) {r k : ℕ} (hk : 1 ≤ k)
    (hrk : r ∣ k) : oreSubmoduleLt F K r ≤ tamoBargPolySpace g r k := fun f₀ hf₀ ↦ by
  refine mem_tamoBargPolySpace_iff.mpr ⟨fun j ↦ if (j : ℕ) = 0 then ⟨f₀, hf₀⟩ else 0, ?_⟩
  rw [Finset.sum_eq_single ⟨0, div_pos_of_dvd hk hrk⟩ (fun j _ h ↦ by
      simp [show (j : ℕ) ≠ 0 from fun h' ↦ h (Fin.ext h')]) (by simp)]; simp
/-- Puncturing `tamoBargCode U g r k` along `𝓤 i ↪ U` equals `gabidulinCode (𝓤 i) r`. -/
theorem rankPuncture_inclusion_tamoBargCode_eq_gabidulinCode [FiniteDimensional F K] {ι : Type*}
    [Fintype ι] {U : Submodule F K} {r k : ℕ} (hr : 1 ≤ r) (hdvd : (r + 1) ∣ finrank F U)
    {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hle : ∀ i, 𝓤 i ≤ U) (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K}
    (hg_deg : qDeg g = r + 1) (hgood : ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u)
    (hk : 1 ≤ k) (hrk : r ∣ k) (hδ : k + k / r - 2 < finrank F U) (i : ι) :
    rankPuncture (Submodule.inclusion (hle i)) (tamoBargCode U g r k) = gabidulinCode (𝓤 i) r := by
  rw [tamoBargCode_def, rankPuncture_inclusion_qPolyCode (hle i)]
  have hscalar : ∀ j : Fin (k / r), ∃ μ : K, ∀ u ∈ 𝓤 i, oreEvalEnd (g ^ (j : ℕ)) u = μ * u := by
    by_cases h2 : 2 * (r + 1) ≤ finrank F U
    · exact fun j ↦ exists_pow_scalar_on_spread hr hdvd h2 hcard hcov hg_deg hgood i (j : ℕ)
    · rcases hdvd with ⟨m', hm'⟩; have hs := div_pos_of_dvd hk hrk
      have hmul : k / r * r = k := Nat.div_mul_cancel hrk
      rw [show m' = 1 by nlinarith, mul_one] at hm'
      have hdiv1 : k / r = 1 := by
        by_contra h; have : 2 * r ≤ k := by nlinarith [show 2 ≤ k / r by omega]
        omega
      exact fun j ↦ ⟨1, fun u _ ↦ by rw [show (j : ℕ) = 0 by have := j.2; omega]; simp⟩
  choose μ hμ using hscalar; refine le_antisymm (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
  · rcases mem_qPolyCode_iff.mp hφ with ⟨p, hp, rfl⟩
    obtain ⟨f, rfl⟩ := mem_tamoBargPolySpace_iff.mp hp
    refine mem_gabidulinCode_iff.mpr ⟨∑ j : Fin (k / r), (f j : OrePoly F K) * OreExtension.C (μ j),
      Submodule.sum_mem _ fun j _ ↦ mul_C_mem_oreSubmoduleLt (f j).2 (μ j), ?_⟩
    ext u; simp only [oreRestrictToSubspace_apply, map_sum, LinearMap.sum_apply,
      oreEvalEnd_mul_apply, oreEvalEnd_C_apply, hμ _ u.1 u.2]
  · rcases mem_gabidulinCode_iff.mp hφ with ⟨f₀, hf₀, rfl⟩
    exact mem_qPolyCode_iff.mpr ⟨f₀, oreSubmoduleLt_le_tamoBargPolySpace g hk hrk hf₀, rfl⟩
/-- Subspace puncturing of `tamoBargCode U g r k` onto `(𝓤 i).comap U.subtype` is L-R equiv. -/
theorem subspacePuncture_tamoBargCode_eq_gabidulinCode [FiniteDimensional F K] {ι : Type*}
    [Fintype ι] {U : Submodule F K} {r k : ℕ} (hr : 1 ≤ r) (hdvd : (r + 1) ∣ finrank F U)
    {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hle : ∀ i, 𝓤 i ≤ U) (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K}
    (hg_deg : qDeg g = r + 1) (hgood : ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u)
    (hk : 1 ≤ k) (hrk : r ∣ k) (hδ : k + k / r - 2 < finrank F U) (i : ι) :
    AreLeftRightEquivalent (subspacePuncture ((𝓤 i).comap U.subtype) (tamoBargCode U g r k))
      (gabidulinCode (𝓤 i) r) := by
  have hlr := areLeftRightEquivalent_rankPuncture_subspacePuncture
    (Submodule.inclusion_injective (hle i)) (tamoBargCode U g r k)
  rw [range_inclusion_eq_comap (hle i), rankPuncture_inclusion_tamoBargCode_eq_gabidulinCode hr
    hdvd hcard hle hcov hg_deg hgood hk hrk hδ i] at hlr; exact hlr.symm
/-- Spread-covering good Ore `tamoBargCode U g r k` has uniform `(r+1)`-local spaces & `r`-LRC. -/
theorem hasUniformLocalSubspaces_tamoBargCode [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    {U : Submodule F K} {r k : ℕ} (hr : 1 ≤ r) (hdvd : (r + 1) ∣ finrank F U)
    {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hle : ∀ i, 𝓤 i ≤ U) (hdim : ∀ i, finrank F (𝓤 i) = r + 1)
    (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K} (hg_deg : qDeg g = r + 1)
    (hgood : ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u) (hk : 1 ≤ k) (hrk : r ∣ k)
    (hδ : k + k / r - 2 < finrank F U) :
    HasUniformLocalSubspaces (tamoBargCode U g r k) r ∧ IsRankLRC (tamoBargCode U g r k) r := by
  set C := tamoBargCode U g r k
  have hlocal : ∀ u : U, u ≠ 0 → ∃ W : Submodule F U, u ∈ W ∧ finrank F W = r + 1 ∧
      ∀ S : Submodule F U, S ≤ W → finrank F S + 1 = finrank F W →
        finrank F (subspacePuncture S C) = finrank F (subspacePuncture W C) := by
    intro u _; obtain ⟨i, hi⟩ := hcov u.1 u.2; let ι_i := Submodule.inclusion (hle i)
    have hι_inj : Function.Injective ι_i := Submodule.inclusion_injective (hle i)
    let W : Submodule F U := (𝓤 i).comap U.subtype
    have hpunct := rankPuncture_inclusion_tamoBargCode_eq_gabidulinCode hr hdvd hcard hle hcov
      hg_deg hgood hk hrk hδ i
    have hW_dim : finrank F W = r + 1 := (finrank_comap_subtype_eq (hle i)).trans (hdim i)
    refine ⟨W, hi, hW_dim, fun S hSW hSdim ↦ ?_⟩
    let S_i : Submodule F (𝓤 i) := S.comap ι_i
    have hinj_c : Function.Injective (ι_i ∘ₗ S_i.subtype) := hι_inj.comp S_i.injective_subtype
    have hrng_c : LinearMap.range (ι_i ∘ₗ S_i.subtype) = S := by
      ext x; exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hx ↦ ⟨⟨⟨x.1, hSW hx⟩, hx⟩, rfl⟩⟩
    have hSi_dim : finrank F S_i = r := by
      have := LinearMap.finrank_range_of_inj hinj_c; rw [hrng_c] at this; omega
    have hdim_W : finrank F (subspacePuncture W C) = finrank F (gabidulinCode (𝓤 i) r) := by
      have h1 := finrank_rankPuncture_eq_finrank_subspacePuncture hι_inj C
      rw [range_inclusion_eq_comap (hle i)] at h1; rw [← h1, hpunct]
    have hdim_S : finrank F (subspacePuncture S C) =
        finrank F (subspacePuncture S_i (gabidulinCode (𝓤 i) r)) := by
      rw [← hrng_c, ← finrank_rankPuncture_eq_finrank_subspacePuncture hinj_c C, rankPuncture_comp,
        hpunct, subspacePuncture_def]
    rw [hdim_S, hdim_W, (isInformationSpace_iff.mp
      (isInformationSpace_gabidulinCode hr (by rw [hdim i]; omega) hSi_dim)).1]
  refine ⟨(hasUniformLocalSubspaces_def C r).symm ▸ fun u hu0 ↦
      let ⟨W, huW, hW_dim, hW_hyp⟩ := hlocal u hu0; ⟨W, huW, hW_dim.le, hW_hyp⟩,
    isRankLRC_iff.mpr fun u hu0 ↦ ?_⟩
  obtain ⟨W, huW, hW_dim, hW_hyp⟩ := hlocal u hu0; let uW : W := ⟨u, huW⟩
  have huW0 : uW ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
  obtain ⟨SW, hc⟩ := Submodule.exists_isCompl (Submodule.span F {uW})
  let S : Submodule F U := SW.map W.subtype; have hSW : S ≤ W := Submodule.map_subtype_le W SW
  have huS : u ∉ S := fun ⟨⟨x, hxW⟩, hxSW, hxu⟩ ↦ huW0 <| by
    have hmem : uW ∈ Submodule.span F {uW} ⊓ SW :=
      ⟨Submodule.subset_span rfl, (Subtype.ext (hxu : x = u) : (⟨x, hxW⟩ : W) = uW) ▸ hxSW⟩
    rwa [hc.disjoint.eq_bot, Submodule.mem_bot] at hmem
  have hsum : 1 + finrank F S = finrank F W := by
    have h := Submodule.finrank_add_eq_of_isCompl hc
    rwa [finrank_span_singleton huW0, ← Submodule.finrank_map_subtype_eq W SW] at h
  have := hW_hyp S hSW (by omega); have := finrank_subspacePuncture_mono
    (le_sup_left : S ≤ S ⊔ Submodule.span F {u}) C; have := finrank_subspacePuncture_mono
    (sup_le hSW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW))) C
  exact hasRankLocality_iff.mpr ⟨S, by omega, isHelperSpace_iff.mpr ⟨huS, by omega⟩⟩
/-- Under spread-covering and good Ore polynomial hypotheses, `tamoBargCode U g r k` is `r`-LRC. -/
theorem isRankLRC_tamoBargCode [FiniteDimensional F K] {ι : Type*} [Fintype ι]
    {U : Submodule F K} {r k : ℕ} (hr : 1 ≤ r) (hdvd : (r + 1) ∣ finrank F U)
    {𝓤 : ι → Submodule F K}
    (hcard : Fintype.card ι * (Fintype.card F ^ (r + 1) - 1) = Fintype.card F ^ finrank F U - 1)
    (hle : ∀ i, 𝓤 i ≤ U) (hdim : ∀ i, finrank F (𝓤 i) = r + 1)
    (hcov : ∀ u ∈ U, ∃ i : ι, u ∈ 𝓤 i) {g : OrePoly F K} (hg_deg : qDeg g = r + 1)
    (hgood : ∀ i : ι, ∃ lam : K, ∀ u ∈ 𝓤 i, oreEvalEnd g u = lam * u) (hk : 1 ≤ k) (hrk : r ∣ k)
    (hδ : k + k / r - 2 < finrank F U) : IsRankLRC (tamoBargCode U g r k) r :=
  (hasUniformLocalSubspaces_tamoBargCode hr hdvd hcard hle hdim hcov hg_deg hgood hk hrk hδ).2
end GoodOreAndTamoBarg
end Papers.arxiv_2607_24295
