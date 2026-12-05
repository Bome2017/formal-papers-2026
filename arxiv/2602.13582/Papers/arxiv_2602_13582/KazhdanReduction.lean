module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard and Luca Sabatini,
"Expanding groups with large diameter", arXiv:2602.13582 (v1),
https://arxiv.org/abs/2602.13582. Original paper copyright (c) 2026 Sean Eberhard and
Luca Sabatini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2602_13582.Defs
public import Papers.arxiv_2602_13582.DiameterLowerBound
public import Papers.arxiv_2602_13582.ExponentialSumsTail

/-!
# Kazhdan Constants, Semidirect Reduction, and Abelian Cayley Eigenvalues (`arXiv:2602.13582v1`)

Formalizes the Section 2 and Section 3.1 Kazhdan-constant toolkit together with the Section 3.2
abelian character diagonalization on the deleted permutation submodule
`V₀ = {v ∈ (ℤ/pℤ)^n | ∑ v_i = 0}` and semidirect-product reduction to permutational exponential
sums from Sean Eberhard and Luca Sabatini, *Expanding groups with large diameter*
(`arXiv:2602.13582v1`).

## Main declarations

- **Cayley multigraphs and Kazhdan-constant inequalities (Sections 2 and 3.1)**:
  `isRegularOfDegree_cayleyMultigraph`, `spectralGap_pos_iff_connected`,
  `kazhdanConstant_mono`, `kazhdanConstant_le_two`, `sqrt_two_le_kazhdanConstant_univ`,
  `div_kazhdanConstant_pow_le`, `kazhdanConstant_sq_bounds_cayleySpectralGap`,
  `isAlmostInvariant_exists_invariant_norm_sub_lt`,
  `isAlmostInvariant_univ_of_kazhdanConstant_pos`, `kazhdanConstant_subgroup_inter_union_le`,
  `kazhdanConstant_quotient_le`, and `semidirectProduct_kazhdanConstant_union_ge`.
- **Permutation orbits and semidirect generating finsets (Section 3.2)**:
  `deletedPermOrbit`, `deletedPermOrbitFinset`, `semidirectGenFinset`, and
  `semidirectGenFinset_stdDiffVec_eq_largeDiamGenFinset`.
- **Abelian Cayley eigenvalues and exponential-sum reduction (Section 3.2)**:
  `deletedPermChar`, `orbitAvg_deletedPermChar_eq_permExpSum`,
  `cayleySpectralGap_deletedPermOrbit_eq`, `cayleySpectralGap_deletedPermOrbit_ge`,
  `kazhdanConstant_eberhardSabatiniGroup_ge_of_cayleySpectralGap`, and
  `kazhdanConstant_eberhardSabatiniGroup_ge`.
-/

namespace Papers.arxiv_2602_13582

open scoped BigOperators Pointwise Papers.arxiv_2602_13582

universe u v

public section

/-! ### Kazhdan Constants and Semidirect Product Bounds (Sections 2 and 3.1) -/

/-- The Cayley multigraph `Cay(G, S)` of a finite group `G` is `2 |S|`-regular. -/
theorem isRegularOfDegree_cayleyMultigraph (G : Type u) [Group G] [Finite G] (S : Set G) :
    (cayleyMultigraph G S).IsRegularOfDegree (2 * S.ncard) :=
  Group.isRegularOfDegree_cayleyMultigraph G S

/-- A finite nontrivial `d`-regular graph has positive spectral gap iff it is connected. -/
theorem spectralGap_pos_iff_connected (Γ : TauCeti.SerreGraph.{u, v}) [Finite Γ.V]
    [Nontrivial Γ.V] {d : ℕ} (hreg : Γ.IsRegularOfDegree d) :
    0 < Γ.spectralGap ↔ Γ.Connected :=
  TauCeti.SerreGraph.spectralGap_pos_iff_connected hreg

/-- Monotonicity of the Kazhdan constant in the generating subset: `S ⊆ T → κ(G, S) ≤ κ(G, T)`
(`\label{lem:kaz-basics}`, (1)). -/
theorem kazhdanConstant_mono {G : Type u} [Group G] {S T : Set G} (hST : S ⊆ T) :
    kazhdanConstant G S ≤ kazhdanConstant G T :=
  Group.kazhdanConstant_mono hST

/-- Universal upper bound `κ(G, S) ≤ 2` (`\label{lem:kaz-basics}`, (2)). -/
theorem kazhdanConstant_le_two (G : Type u) [Group G] (S : Set G) :
    kazhdanConstant G S ≤ 2 :=
  Group.kazhdanConstant_le_two G S

/-- For every nontrivial finite group `G`, `√2 ≤ κ(G, G)` (`\label{lem:kaz-basics}`, (3)). -/
theorem sqrt_two_le_kazhdanConstant_univ (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    Real.sqrt 2 ≤ kazhdanConstant G Set.univ :=
  Group.sqrt_two_le_kazhdanConstant_univ G

/-- Word-power inequality `(1 / n) * κ(G, S ^ n) ≤ κ(G, S)` for `0 < n`
(`\label{lem:kaz-basics}`, (4)). -/
theorem div_kazhdanConstant_pow_le {G : Type u} [Group G] (S : Set G) {n : ℕ} (hn : 0 < n) :
    (1 / (n : ℝ)) * kazhdanConstant G (S ^ n) ≤ kazhdanConstant G S :=
  Group.div_kazhdanConstant_pow_le S hn

/-- de la Harpe–Robertson–Valette two-sided comparison between Kazhdan constant and Cayley
spectral gap: `κ(G, S)^2 / (2 |S|) ≤ gap(G, S) ≤ κ(G, S)^2 / 2`. -/
theorem kazhdanConstant_sq_bounds_cayleySpectralGap {G : Type u} [Group G] [Finite G]
    [Nontrivial G] {S : Set G} (hS : S.Nonempty) :
    kazhdanConstant G S ^ 2 / (2 * (S.ncard : ℝ)) ≤ cayleySpectralGap G S ∧
      cayleySpectralGap G S ≤ kazhdanConstant G S ^ 2 / 2 :=
  Group.kazhdanConstant_sq_bounds_cayleySpectralGap hS

/-- Almost-invariant projection lemma: in a unitary representation `π` of a finite group `G`
with `0 < κ(G, S)`, any `(S, ε)`-almost-invariant vector `ξ` lies within distance
`(ε / κ(G, S)) * ‖ξ‖` of `π.invariants` (`\label{lemSean1}`, (i)). -/
theorem isAlmostInvariant_exists_invariant_norm_sub_lt
    {G : Type u} [Group G] [Finite G] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) {S : Set G} {ε : ℝ} {ξ : V}
    (hξ : IsAlmostInvariant π S ε ξ) (hκ : 0 < kazhdanConstant G S) :
    ∃ ξ₁ ∈ π.invariants, ‖ξ - ξ₁‖ < (ε / kazhdanConstant G S) * ‖ξ‖ :=
  ContRepresentation.IsAlmostInvariant.exists_invariant_norm_sub_lt hπ hξ hκ

/-- Uniform almost-invariance upgrade: if `0 < κ(G, S)`, every `(S, ε)`-almost-invariant vector
in a unitary representation of a finite group `G` is `(G, 2 ε / κ(G, S))`-almost-invariant
(`\label{lemSean1}`, (ii)). -/
theorem isAlmostInvariant_univ_of_kazhdanConstant_pos
    {G : Type u} [Group G] [Finite G] {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) {S : Set G} {ε : ℝ} {ξ : V}
    (hξ : IsAlmostInvariant π S ε ξ) (hκ : 0 < kazhdanConstant G S) :
    IsAlmostInvariant π Set.univ (2 * (ε / kazhdanConstant G S)) ξ :=
  ContRepresentation.IsAlmostInvariant.univ_of_kazhdanConstant_pos hπ hξ hκ

/-- Subgroup restriction inequality: `(1 / 2) * κ(G, S ∪ H) * κ(H, S ∩ H) ≤ κ(G, S)`. -/
theorem kazhdanConstant_subgroup_inter_union_le
    {G : Type u} [Group G] [Finite G] (H : Subgroup G) (S : Set G) :
    (1 / 2) * kazhdanConstant G (S ∪ (H : Set G)) * kazhdanConstant H (Subtype.val ⁻¹' S) ≤
      kazhdanConstant G S :=
  Group.kazhdanConstant_subgroup_inter_union_le H S

/-- Normal quotient inequality: `(1 / 4) * κ(G / N, mk '' S) ≤ κ(G, S ∪ N)`. -/
theorem kazhdanConstant_quotient_le
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (S : Set G) :
    (1 / 4) * kazhdanConstant (G ⧸ N) (QuotientGroup.mk '' S) ≤
      kazhdanConstant G (S ∪ (N : Set G)) :=
  Group.kazhdanConstant_quotient_le N S

/-- Semidirect-product Kazhdan constant lower bound:
`(√2 / 48) * κ(N, S^H) * κ(H, T) ≤ κ(N ⋊[φ] H, inl(S) ∪ inr(T))`. -/
theorem semidirectProduct_kazhdanConstant_union_ge
    {N : Type u} {H : Type v} [Group N] [Group H] [Finite N] [Finite H]
    (φ : H →* MulAut N) (S : Set N) (T : Set H) :
    (Real.sqrt 2 / 48) * kazhdanConstant N {y | ∃ s ∈ S, ∃ h : H, y = φ h s} *
      kazhdanConstant H T ≤
      kazhdanConstant (N ⋊[φ] H) (SemidirectProduct.inl '' S ∪ SemidirectProduct.inr '' T) :=
  SemidirectProduct.kazhdanConstant_union_ge φ S T

/-! ### Permutation Orbits in `V₀` and Semidirect Generating Finsets (Section 3.2) -/

/-- The `S_n`-orbit `v^{S_n}` of `v : deletedPermSubmodule n p` inside the multiplicative normal
subgroup `Multiplicative (deletedPermSubmodule n p)` under `deletedPermMulAction n p`. -/
def deletedPermOrbit (n p : ℕ) (v : deletedPermSubmodule n p) :
    Set (Multiplicative (deletedPermSubmodule n p)) :=
  Set.range fun σ : Equiv.Perm (Fin n) ↦
    deletedPermMulAction n p σ (Multiplicative.ofAdd v)

lemma deletedPermOrbit_def (n p : ℕ) (v : deletedPermSubmodule n p) :
    deletedPermOrbit n p v =
      Set.range fun σ : Equiv.Perm (Fin n) ↦
        deletedPermMulAction n p σ (Multiplicative.ofAdd v) := (rfl)

@[simp, grind =]
lemma mem_deletedPermOrbit_iff {n p : ℕ} {v : deletedPermSubmodule n p}
    {y : Multiplicative (deletedPermSubmodule n p)} :
    y ∈ deletedPermOrbit n p v ↔
      ∃ σ : Equiv.Perm (Fin n),
        deletedPermMulAction n p σ (Multiplicative.ofAdd v) = y := Iff.rfl

/-- Every `S_n`-orbit `deletedPermOrbit n p v` is nonempty, containing `Multiplicative.ofAdd v`. -/
theorem deletedPermOrbit_nonempty (n p : ℕ) (v : deletedPermSubmodule n p) :
    (deletedPermOrbit n p v).Nonempty :=
  ⟨Multiplicative.ofAdd v, 1, by simp⟩

/-- Finite-set version of the `S_n`-orbit `v^{S_n}` in
`Multiplicative (deletedPermSubmodule n p)`. -/
noncomputable def deletedPermOrbitFinset {n p : ℕ} (v : deletedPermSubmodule n p) :
    Finset (Multiplicative (deletedPermSubmodule n p)) := by
  classical
  exact Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦
    deletedPermMulAction n p σ (Multiplicative.ofAdd v)

lemma deletedPermOrbitFinset_def {n p : ℕ} (v : deletedPermSubmodule n p)
    [DecidableEq (Multiplicative (deletedPermSubmodule n p))] :
    deletedPermOrbitFinset v =
      Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦
        deletedPermMulAction n p σ (Multiplicative.ofAdd v) := by
  dsimp only [deletedPermOrbitFinset]
  congr 1
  exact Subsingleton.elim _ _

@[simp, grind =]
lemma mem_deletedPermOrbitFinset_iff {n p : ℕ} {v : deletedPermSubmodule n p}
    {y : Multiplicative (deletedPermSubmodule n p)} :
    y ∈ deletedPermOrbitFinset v ↔
      ∃ σ : Equiv.Perm (Fin n),
        deletedPermMulAction n p σ (Multiplicative.ofAdd v) = y := by
  classical
  simp [deletedPermOrbitFinset_def]

@[simp]
lemma coe_deletedPermOrbitFinset {n p : ℕ} (v : deletedPermSubmodule n p) :
    (deletedPermOrbitFinset v : Set (Multiplicative (deletedPermSubmodule n p))) =
      deletedPermOrbit n p v := by
  ext y
  simp

/-- `deletedPermOrbitFinset v` is nonempty for all `n, p` and `v`. -/
theorem deletedPermOrbitFinset_nonempty {n p : ℕ} (v : deletedPermSubmodule n p) :
    (deletedPermOrbitFinset v).Nonempty :=
  Finset.coe_nonempty.mp (by rw [coe_deletedPermOrbitFinset]; exact deletedPermOrbit_nonempty n p v)

/-- Generating finset `{inl v} ∪ inr(T)` inside `EberhardSabatiniGroup n p` associated to a normal
vector `v : deletedPermSubmodule n p` and a subset `T : Finset (Equiv.Perm (Fin n))`. -/
def semidirectGenFinset {n p : ℕ} (v : deletedPermSubmodule n p)
    (T : Finset (Equiv.Perm (Fin n))) : Finset (EberhardSabatiniGroup n p) :=
  {SemidirectProduct.inl (Multiplicative.ofAdd v)} ∪ T.image SemidirectProduct.inr

lemma semidirectGenFinset_def {n p : ℕ} (v : deletedPermSubmodule n p)
    (T : Finset (Equiv.Perm (Fin n))) :
    semidirectGenFinset v T =
      {SemidirectProduct.inl (Multiplicative.ofAdd v)} ∪ T.image SemidirectProduct.inr := (rfl)

@[simp, grind =]
lemma mem_semidirectGenFinset_iff {n p : ℕ} {v : deletedPermSubmodule n p}
    {T : Finset (Equiv.Perm (Fin n))} {g : EberhardSabatiniGroup n p} :
    g ∈ semidirectGenFinset v T ↔
      g = SemidirectProduct.inl (Multiplicative.ofAdd v) ∨
        ∃ σ ∈ T, SemidirectProduct.inr σ = g := by
  simp [semidirectGenFinset_def]

@[simp]
lemma coe_semidirectGenFinset {n p : ℕ} (v : deletedPermSubmodule n p)
    (T : Finset (Equiv.Perm (Fin n))) :
    (semidirectGenFinset v T : Set (EberhardSabatiniGroup n p)) =
      {SemidirectProduct.inl (Multiplicative.ofAdd v)} ∪
        SemidirectProduct.inr '' (T : Set (Equiv.Perm (Fin n))) := by
  ext g
  simp [semidirectGenFinset_def]

/-- `semidirectGenFinset v T` has cardinality at most `T.card + 1`. -/
theorem card_semidirectGenFinset_le {n p : ℕ} (v : deletedPermSubmodule n p)
    (T : Finset (Equiv.Perm (Fin n))) :
    (semidirectGenFinset v T).card ≤ T.card + 1 := by
  rw [semidirectGenFinset_def]
  calc
    ({SemidirectProduct.inl (Multiplicative.ofAdd v)} ∪ T.image SemidirectProduct.inr).card
        ≤ ({SemidirectProduct.inl (Multiplicative.ofAdd v)} :
            Finset (EberhardSabatiniGroup n p)).card +
          (T.image SemidirectProduct.inr).card := Finset.card_union_le _ _
    _ ≤ 1 + T.card := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_image_le 1
    _ = T.card + 1 := Nat.add_comm 1 T.card

/-- `semidirectGenFinset v T` is always nonempty. -/
theorem semidirectGenFinset_nonempty {n p : ℕ} (v : deletedPermSubmodule n p)
    (T : Finset (Equiv.Perm (Fin n))) :
    (semidirectGenFinset v T).Nonempty :=
  ⟨SemidirectProduct.inl (Multiplicative.ofAdd v), mem_semidirectGenFinset_iff.mpr (Or.inl rfl)⟩

/-- Specializing `semidirectGenFinset` to `stdDiffVec` and `stdPermGenFinset` recovers
`largeDiamGenFinset`. -/
theorem semidirectGenFinset_stdDiffVec_eq_largeDiamGenFinset (n p : ℕ) :
    semidirectGenFinset (stdDiffVec n p) (stdPermGenFinset n) =
      largeDiamGenFinset n p := by
  rw [semidirectGenFinset_def, largeDiamGenFinset_def, Finset.singleton_union]

/-! ### Abelian Character Diagonalization and Exponential-Sum Reduction (Section 3.2) -/

/-- Multiplicative complex character `u ↦ e_p(⟨u, w⟩)` on
`Multiplicative (deletedPermSubmodule n p)` determined by an ambient vector `w : Fin n → ZMod p`. -/
noncomputable def deletedPermChar {n p : ℕ} [NeZero p] (w : Fin n → ZMod p) :
    Multiplicative (deletedPermSubmodule n p) →* ℂ where
  toFun u := expChar p (dotProduct (Multiplicative.toAdd u).1 w)
  map_one' := by simp [dotProduct]
  map_mul' u₁ u₂ := by
    have hadd :
        dotProduct (Multiplicative.toAdd (u₁ * u₂)).1 w =
          dotProduct (Multiplicative.toAdd u₁).1 w +
            dotProduct (Multiplicative.toAdd u₂).1 w := by
      change dotProduct ((Multiplicative.toAdd u₁).1 + (Multiplicative.toAdd u₂).1) w = _
      exact add_dotProduct _ _ w
    rw [hadd]
    exact AddChar.map_add_eq_mul (ZMod.stdAddChar (N := p)) _ _

lemma deletedPermChar_def {n p : ℕ} [NeZero p] (w : Fin n → ZMod p)
    (u : Multiplicative (deletedPermSubmodule n p)) :
    deletedPermChar w u = expChar p (dotProduct (Multiplicative.toAdd u).1 w) := (rfl)

@[simp, grind =]
lemma deletedPermChar_apply {n p : ℕ} [NeZero p] (w : Fin n → ZMod p)
    (u : Multiplicative (deletedPermSubmodule n p)) :
    deletedPermChar w u = expChar p (dotProduct (Multiplicative.toAdd u).1 w) := (rfl)

lemma norm_deletedPermChar {n p : ℕ} [NeZero p] (w : Fin n → ZMod p)
    (u : Multiplicative (deletedPermSubmodule n p)) :
    ‖deletedPermChar w u‖ = 1 :=
  norm_expChar p _

/-- Orbit-stabilizer identity equating the uniform average of `deletedPermChar w` over the set orbit
`deletedPermOrbitFinset v` with the permutational exponential sum `permExpSum v.1 w`. -/
theorem orbitAvg_deletedPermChar_eq_permExpSum {n p : ℕ} [NeZero p]
    (v : deletedPermSubmodule n p) (w : Fin n → ZMod p) :
    ((deletedPermOrbitFinset v).card : ℂ)⁻¹ *
        ∑ y ∈ deletedPermOrbitFinset v, deletedPermChar w y =
      permExpSum v.1 w := by
  classical
  let x₀ : Multiplicative (deletedPermSubmodule n p) := Multiplicative.ofAdd v
  let act : Equiv.Perm (Fin n) → Multiplicative (deletedPermSubmodule n p) :=
    fun σ ↦ deletedPermMulAction n p σ x₀
  set orb : Finset (Multiplicative (deletedPermSubmodule n p)) := deletedPermOrbitFinset v
  have horb_eq : orb = Finset.univ.image act := deletedPermOrbitFinset_def v
  let F : Multiplicative (deletedPermSubmodule n p) → Finset (Equiv.Perm (Fin n)) :=
    fun y ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ act σ = y
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), act σ ∈ orb := fun σ _ ↦ by
    rw [horb_eq]; exact Finset.mem_image_of_mem act (Finset.mem_univ σ)
  have hcard_fib : ∀ y ∈ orb, (F y).card = (F x₀).card := fun y hy ↦ by
    rw [horb_eq, Finset.mem_image] at hy
    obtain ⟨τ, _, rfl⟩ := hy
    refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro σ hσ
      have hact : act σ = act τ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [act] at hact ⊢
      rw [map_mul, MulAut.mul_apply, hact, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, MulAut.one_apply]
    · intro σ hσ
      have hact : act σ = x₀ := (Finset.mem_filter.mp hσ).2
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      dsimp only [act] at hact ⊢
      rw [map_mul, MulAut.mul_apply, hact]
  have hfac_eq : orb.card * (F x₀).card = Nat.factorial n := by
    have huniv :
        (Finset.univ : Finset (Equiv.Perm (Fin n))).card = ∑ y ∈ orb, (F y).card := by
      simpa [F] using
        (Finset.card_eq_sum_card_fiberwise (f := act) (s := Finset.univ) (t := orb) hmaps)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at huniv
    rw [huniv, Finset.sum_congr rfl hcard_fib, Finset.sum_const, smul_eq_mul]
  have hsum_fib :
      (∑ σ : Equiv.Perm (Fin n), deletedPermChar w (act σ)) =
        ((F x₀).card : ℂ) * ∑ y ∈ orb, deletedPermChar w y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := act) hmaps]
    have hinner : ∀ y ∈ orb,
        (∑ σ ∈ F y, deletedPermChar w (act σ)) =
          ((F x₀).card : ℂ) * deletedPermChar w y := fun y hy ↦ by
      have hconst :
          (∑ σ ∈ F y, deletedPermChar w (act σ)) = ∑ _σ ∈ F y, deletedPermChar w y :=
        Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_fib y hy]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hdot : ∀ σ : Equiv.Perm (Fin n),
      deletedPermChar w (act σ) = expChar p (dotProduct v.1 (permActVec σ w)) := fun σ ↦ by
    rw [deletedPermChar_apply]
    congr 1
    simp only [act, x₀, dotProduct]
    have hcoord : ∀ i : Fin n,
        (Multiplicative.toAdd (deletedPermMulAction n p σ (Multiplicative.ofAdd v))).1 i * w i =
          v.1 (σ⁻¹ i) * w i := fun i ↦ by rw [toAdd_deletedPermMulAction_coe_apply, toAdd_ofAdd]
    simp_rw [hcoord]
    rw [← Equiv.sum_comp σ (fun i ↦ v.1 (σ⁻¹ i) * w i)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [permActVec_apply]
  rw [permExpSum_def]
  simp_rw [← hdot]
  rw [hsum_fib]
  have horb_ne : (orb.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (deletedPermOrbitFinset_nonempty v)).ne'
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfacC : (orb.card : ℂ) * ((F x₀).card : ℂ) = (Nat.factorial n : ℂ) := by
    exact_mod_cast hfac_eq
  have hF_ne : ((F x₀).card : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfacC; exact hfac_ne hfacC.symm
  rw [← hfacC]
  field_simp [horb_ne, hF_ne]

end

private def padZeroVec {n p : ℕ} (a : Fin (n - 1) → ZMod p) : Fin n → ZMod p :=
  fun i ↦ if hi : (i : ℕ) < n - 1 then a ⟨i.1, hi⟩ else 0

private lemma padZeroVec_zero (n p : ℕ) : padZeroVec (0 : Fin (n - 1) → ZMod p) = 0 := by
  ext i; simp [padZeroVec]

private lemma padZeroVec_sub {n p : ℕ} (a b : Fin (n - 1) → ZMod p) :
    padZeroVec a - padZeroVec b = padZeroVec (a - b) := by
  ext i; simp only [Pi.sub_apply, padZeroVec]; split_ifs <;> simp

private lemma padZeroVec_mem_constSubmodule_iff {n p : ℕ} (hn : 1 ≤ n)
    {a : Fin (n - 1) → ZMod p} :
    padZeroVec a ∈ constSubmodule n p ↔ a = 0 := by
  rw [mem_constSubmodule_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ha ↦ ⟨0, by rw [ha, padZeroVec_zero]; rfl⟩⟩
  have hlast : padZeroVec a ⟨n - 1, by omega⟩ = c := congrFun hc ⟨n - 1, by omega⟩
  simp only [padZeroVec, lt_self_iff_false, ↓reduceDIte] at hlast
  ext k
  have hk : padZeroVec a ⟨k.1, by omega⟩ = c := congrFun hc ⟨k.1, by omega⟩
  simpa [padZeroVec, k.2, ← hlast] using hk

private lemma sum_fin_pred_add_last {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = (∑ k : Fin (n - 1), f ⟨k.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  congr 1

private lemma expChar_sum {ι : Type*} {p : ℕ} [NeZero p] (s : Finset ι) (f : ι → ZMod p) :
    expChar p (∑ i ∈ s, f i) = ∏ i ∈ s, expChar p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    exact AddChar.map_add_eq_mul (ZMod.stdAddChar (N := p)) _ _

private lemma nontrivial_multiplicative_deletedPermSubmodule {n p : ℕ} (hn : 2 ≤ n)
    [Fact p.Prime] :
    Nontrivial (Multiplicative (deletedPermSubmodule n p)) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [Fintype.card_congr Multiplicative.toAdd, card_deletedPermSubmodule (by omega : 1 ≤ n)]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  calc
    1 < 2 ^ 1 := by omega
    _ ≤ p ^ (n - 1) := (Nat.pow_le_pow_left hp _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

public section

/-- Exact eigenvalue identity for the abelian Cayley multigraph on `V₀`: for `2 ≤ n`, prime `p`,
and `v ∈ deletedPermSubmodule n p`, the spectral gap of `Cay(V₀, v^{S_n})` equals
`1 - max_{w ∈ V \ ⟨1⟩} Re(permExpSum v w)`. -/
theorem cayleySpectralGap_deletedPermOrbit_eq {n p : ℕ} (hn : 2 ≤ n) [Fact p.Prime]
    (v : deletedPermSubmodule n p) :
    cayleySpectralGap (Multiplicative (deletedPermSubmodule n p))
        (deletedPermOrbit n p v) =
      1 - (nonconstVecFinset n p).sup' (nonconstVecFinset_nonempty hn)
        (fun w ↦ (permExpSum v.1 w).re) := by
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (Multiplicative (deletedPermSubmodule n p)) :=
    nontrivial_multiplicative_deletedPermSubmodule hn
  let A := Multiplicative (deletedPermSubmodule n p)
  let ι := Fin (n - 1) → ZMod p
  have hcard : Fintype.card ι = Fintype.card A := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_congr Multiplicative.toAdd, card_deletedPermSubmodule hn1]
  let χ : ι → A →* ℂ := fun a ↦ deletedPermChar (padZeroVec a)
  have hnorm : ∀ (a : ι) (u : A), ‖χ a u‖ = 1 := fun a u ↦ norm_deletedPermChar _ u
  have hi₀ : ∀ u : A, χ 0 u = 1 := fun u ↦ by
    dsimp only [χ]
    rw [padZeroVec_zero, deletedPermChar_apply, dotProduct_zero, expChar_zero]
  have horth : ∀ a b : ι, a ≠ b → ∑ u : A, χ a u * star (χ b u) = 0 := by
    intro a b hab
    have hex_k : ∃ k₀ : Fin (n - 1), a k₀ ≠ b k₀ := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex_k
    have hterm : ∀ u : A,
        χ a u * star (χ b u) =
          expChar p
            (∑ k : Fin (n - 1),
              (a k - b k) * deletedPermEquivFinPred hn1 (Multiplicative.toAdd u) k) := fun u ↦ by
      dsimp only [χ]
      rw [deletedPermChar_apply, deletedPermChar_apply, ← expChar_sub]
      congr 1
      have hsub :
          dotProduct (Multiplicative.toAdd u).1 (padZeroVec a) -
              dotProduct (Multiplicative.toAdd u).1 (padZeroVec b) =
            dotProduct (Multiplicative.toAdd u).1 (padZeroVec (a - b)) := by
        rw [← dotProduct_sub, padZeroVec_sub]
      rw [hsub, dotProduct, sum_fin_pred_add_last hn1]
      have hlast :
          (Multiplicative.toAdd u).1 ⟨n - 1, by omega⟩ *
            padZeroVec (a - b) ⟨n - 1, by omega⟩ = 0 := by simp [padZeroVec]
      rw [hlast, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [padZeroVec, k.2, ↓reduceDIte, Fin.eta, deletedPermEquivFinPred_apply]
        exact mul_comm _ _
    simp_rw [hterm]
    let eqv : A ≃ (Fin (n - 1) → ZMod p) := Multiplicative.toAdd.trans (deletedPermEquivFinPred hn1)
    rw [← eqv.symm.sum_comp]
    have hsimp :
        (∑ ω : Fin (n - 1) → ZMod p,
          expChar p
            (∑ k : Fin (n - 1),
              (a k - b k) * deletedPermEquivFinPred hn1 (Multiplicative.toAdd (eqv.symm ω)) k)) =
          ∑ ω : Fin (n - 1) → ZMod p,
            ∏ k : Fin (n - 1), expChar p ((a k - b k) * ω k) :=
      Finset.sum_congr rfl fun ω _ ↦ by
        have heqv : deletedPermEquivFinPred hn1 (Multiplicative.toAdd (eqv.symm ω)) = ω :=
          eqv.apply_symm_apply ω
        rw [heqv, expChar_sum]
    rw [hsimp,
      ← Fintype.prod_sum (fun (k : Fin (n - 1)) (x : ZMod p) ↦ expChar p ((a k - b k) * x))]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (sum_expChar_mul_eq_zero (sub_ne_zero.mpr hk₀))
  rw [← coe_deletedPermOrbitFinset]
  refine (Group.cayleySpectralGap_eq_one_sub_sup_of_characters
    (deletedPermOrbitFinset_nonempty v) hcard χ hnorm horth 0 hi₀).trans (congrArg (1 - ·) ?_)
  have havg_re : ∀ a : ι,
      ((deletedPermOrbitFinset v).card : ℝ)⁻¹ *
          ∑ s ∈ deletedPermOrbitFinset v, (χ a s).re =
        (permExpSum v.1 (padZeroVec a)).re := fun a ↦ by
    have hC := congrArg Complex.re (orbitAvg_deletedPermChar_eq_permExpSum v (padZeroVec a))
    have hcast :
        ((((deletedPermOrbitFinset v).card : ℝ)⁻¹ : ℝ) : ℂ) =
          ((deletedPermOrbitFinset v).card : ℂ)⁻¹ := by push_cast; rfl
    rw [← hcast, Complex.re_ofReal_mul, Complex.re_sum] at hC
    exact hC
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a ha ↦ ?_
    rw [havg_re a]
    have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hmem : padZeroVec a ∈ nonconstVecFinset n p :=
      mem_nonconstVecFinset_iff.mpr (mt (padZeroVec_mem_constSubmodule_iff hn1).mp ha_ne)
    exact Finset.le_sup' (fun w ↦ (permExpSum v.1 w).re) hmem
  · refine Finset.sup'_le _ _ fun w hw ↦ ?_
    have hw_nc : w ∉ constSubmodule n p := mem_nonconstVecFinset_iff.mp hw
    let c : ZMod p := -w ⟨n - 1, by omega⟩
    let w' : Fin n → ZMod p := w + Function.const (Fin n) c
    let a : ι := fun k ↦ w' ⟨k.1, by omega⟩
    have hw'_eq : padZeroVec a = w' := by
      ext i
      by_cases hi : (i : ℕ) < n - 1
      · simp [padZeroVec, hi, a]
      · have hi_last : i = ⟨n - 1, by omega⟩ := Fin.ext (by omega : (i : ℕ) = n - 1)
        rw [hi_last]
        simp [padZeroVec, w', c]
    have ha_ne : a ≠ 0 := fun ha0 ↦ by
      have hw'_zero : w' = 0 := by rw [← hw'_eq, ha0, padZeroVec_zero]
      refine hw_nc (mem_constSubmodule_iff.mpr ⟨-c, ?_⟩)
      ext i
      have hi : w i + c = 0 := congrFun hw'_zero i
      exact eq_neg_of_add_eq_zero_left hi
    have ha_mem : a ∈ (Finset.univ : Finset ι).erase 0 :=
      Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩
    have hperm_eq : permExpSum v.1 (padZeroVec a) = permExpSum v.1 w := by
      rw [hw'_eq]
      exact permExpSum_add_const v.2 w c
    calc
      (permExpSum v.1 w).re = (permExpSum v.1 (padZeroVec a)).re := by rw [hperm_eq]
      _ = ((deletedPermOrbitFinset v).card : ℝ)⁻¹ *
            ∑ s ∈ deletedPermOrbitFinset v, (χ a s).re := (havg_re a).symm
      _ ≤ (Finset.univ.erase (0 : ι)).sup'
            (Group.univ_erase_nonempty_of_card_eq hcard 0)
            (fun b ↦ ((deletedPermOrbitFinset v).card : ℝ)⁻¹ *
              ∑ s ∈ deletedPermOrbitFinset v, (χ b s).re) :=
        Finset.le_sup'
          (fun b ↦ ((deletedPermOrbitFinset v).card : ℝ)⁻¹ *
            ∑ s ∈ deletedPermOrbitFinset v, (χ b s).re) ha_mem

/-- Exponential-sum lower bound on `cayleySpectralGap` of `deletedPermOrbit n p v`: if
`‖permExpSum v.1 w‖ ≤ 1 - ε` for every nonconstant `w ∈ (ℤ/pℤ)^n`, then `ε` is at most
`cayleySpectralGap (Multiplicative (deletedPermSubmodule n p)) (deletedPermOrbit n p v)`. -/
theorem cayleySpectralGap_deletedPermOrbit_ge {n p : ℕ} (hn : 2 ≤ n) [Fact p.Prime]
    {v : deletedPermSubmodule n p} {ε : ℝ}
    (hbound : ∀ w : Fin n → ZMod p, w ∉ constSubmodule n p → ‖permExpSum v.1 w‖ ≤ 1 - ε) :
    ε ≤ cayleySpectralGap (Multiplicative (deletedPermSubmodule n p))
      (deletedPermOrbit n p v) := by
  rw [cayleySpectralGap_deletedPermOrbit_eq hn v]
  have hsup_le :
      (nonconstVecFinset n p).sup' (nonconstVecFinset_nonempty hn)
        (fun w ↦ (permExpSum v.1 w).re) ≤ 1 - ε :=
    Finset.sup'_le _ _ fun w hw ↦
      (Complex.re_le_norm _).trans (hbound w (mem_nonconstVecFinset_iff.mp hw))
  linarith

/-- Quantitative Kazhdan lower bound on `EberhardSabatiniGroup n p = V₀ ⋊ S_n` in terms of
`cayleySpectralGap` on `V₀` and `kazhdanConstant` on `S_n`:
`(1 / 24) * √(gap(V₀, v^{S_n})) * κ(S_n, T) ≤ κ(G, {inl v} ∪ inr(T))`. -/
theorem kazhdanConstant_eberhardSabatiniGroup_ge_of_cayleySpectralGap
    {n p : ℕ} (hn : 2 ≤ n) [Fact p.Prime]
    (v : deletedPermSubmodule n p) (T : Set (Equiv.Perm (Fin n))) :
    (1 / 24 : ℝ) *
        Real.sqrt
          (cayleySpectralGap (Multiplicative (deletedPermSubmodule n p))
            (deletedPermOrbit n p v)) *
        kazhdanConstant (Equiv.Perm (Fin n)) T ≤
      kazhdanConstant (EberhardSabatiniGroup n p)
        ({SemidirectProduct.inl (Multiplicative.ofAdd v)} ∪
          SemidirectProduct.inr '' T) := by
  let N := Multiplicative (deletedPermSubmodule n p)
  have : Nontrivial N := nontrivial_multiplicative_deletedPermSubmodule hn
  have hsemi :=
    semidirectProduct_kazhdanConstant_union_ge (deletedPermMulAction n p)
      ({Multiplicative.ofAdd v} : Set N) T
  have horb_set :
      {y : N | ∃ s ∈ ({Multiplicative.ofAdd v} : Set N),
        ∃ σ : Equiv.Perm (Fin n), y = deletedPermMulAction n p σ s} =
        deletedPermOrbit n p v := by
    ext y
    rw [Set.mem_ofPred_eq, mem_deletedPermOrbit_iff]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    exact exists_congr fun _ ↦ eq_comm
  rw [horb_set, Set.image_singleton] at hsemi
  have hdhrv :=
    Group.cayleySpectralGap_le_kazhdanConstant_sq_div_two (deletedPermOrbit_nonempty n p v)
  have hsq :
      2 * cayleySpectralGap N (deletedPermOrbit n p v) ≤
        kazhdanConstant N (deletedPermOrbit n p v) ^ 2 := by linarith
  have hkazN_nn : 0 ≤ kazhdanConstant N (deletedPermOrbit n p v) :=
    Group.kazhdanConstant_nonneg _ _
  have hsqrt_le :
      Real.sqrt 2 * Real.sqrt (cayleySpectralGap N (deletedPermOrbit n p v)) ≤
        kazhdanConstant N (deletedPermOrbit n p v) := by
    calc
      Real.sqrt 2 * Real.sqrt (cayleySpectralGap N (deletedPermOrbit n p v))
          = Real.sqrt (2 * cayleySpectralGap N (deletedPermOrbit n p v)) :=
            (Real.sqrt_mul two_pos.le _).symm
      _ ≤ Real.sqrt (kazhdanConstant N (deletedPermOrbit n p v) ^ 2) :=
            Real.sqrt_le_sqrt hsq
      _ = kazhdanConstant N (deletedPermOrbit n p v) := Real.sqrt_sq hkazN_nn
  have hcoeff :
      (1 / 24 : ℝ) * Real.sqrt (cayleySpectralGap N (deletedPermOrbit n p v)) =
        (Real.sqrt 2 / 48) *
          (Real.sqrt 2 * Real.sqrt (cayleySpectralGap N (deletedPermOrbit n p v))) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    linear_combination
      (1 / 48 : ℝ) * Real.sqrt (cayleySpectralGap N (deletedPermOrbit n p v)) * h2.symm
  have hkazH_nn : 0 ≤ kazhdanConstant (Equiv.Perm (Fin n)) T :=
    Group.kazhdanConstant_nonneg _ _
  calc
    (1 / 24 : ℝ) * Real.sqrt (cayleySpectralGap N (deletedPermOrbit n p v)) *
        kazhdanConstant (Equiv.Perm (Fin n)) T
        = (Real.sqrt 2 / 48) *
            (Real.sqrt 2 * Real.sqrt (cayleySpectralGap N (deletedPermOrbit n p v))) *
            kazhdanConstant (Equiv.Perm (Fin n)) T := by rw [hcoeff]
    _ ≤ (Real.sqrt 2 / 48) * kazhdanConstant N (deletedPermOrbit n p v) *
          kazhdanConstant (Equiv.Perm (Fin n)) T :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hkazH_nn
    _ ≤ kazhdanConstant (EberhardSabatiniGroup n p)
          ({SemidirectProduct.inl (Multiplicative.ofAdd v)} ∪ SemidirectProduct.inr '' T) := hsemi

/-- Combined reduction inequality bounding `kazhdanConstant (EberhardSabatiniGroup n p)` below
by `(1 / 24) * √ε_exp * ε_kaz` from a permutational exponential-sum bound `1 - ε_exp` and a
symmetric-group Kazhdan bound `ε_kaz`. -/
theorem kazhdanConstant_eberhardSabatiniGroup_ge
    {n p : ℕ} (hn : 2 ≤ n) [Fact p.Prime]
    {v : deletedPermSubmodule n p} {T : Set (Equiv.Perm (Fin n))}
    {ε_exp ε_kaz : ℝ}
    (hbound : ∀ w : Fin n → ZMod p, w ∉ constSubmodule n p → ‖permExpSum v.1 w‖ ≤ 1 - ε_exp)
    (hT : ε_kaz ≤ kazhdanConstant (Equiv.Perm (Fin n)) T) :
    (1 / 24 : ℝ) * Real.sqrt ε_exp * ε_kaz ≤
      kazhdanConstant (EberhardSabatiniGroup n p)
        ({SemidirectProduct.inl (Multiplicative.ofAdd v)} ∪ SemidirectProduct.inr '' T) := by
  rcases lt_or_ge ε_kaz 0 with hneg | hε_kaz
  · have hle0 : (1 / 24 : ℝ) * Real.sqrt ε_exp * ε_kaz ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
    exact hle0.trans (Group.kazhdanConstant_nonneg _ _)
  · have hgap := cayleySpectralGap_deletedPermOrbit_ge hn hbound
    have hsqrt : Real.sqrt ε_exp ≤
        Real.sqrt
          (cayleySpectralGap (Multiplicative (deletedPermSubmodule n p))
            (deletedPermOrbit n p v)) :=
      Real.sqrt_le_sqrt hgap
    calc
      (1 / 24 : ℝ) * Real.sqrt ε_exp * ε_kaz
          ≤ (1 / 24 : ℝ) *
              Real.sqrt
                (cayleySpectralGap (Multiplicative (deletedPermSubmodule n p))
                  (deletedPermOrbit n p v)) *
              kazhdanConstant (Equiv.Perm (Fin n)) T :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hT hε_kaz (by positivity)
      _ ≤ kazhdanConstant (EberhardSabatiniGroup n p)
            ({SemidirectProduct.inl (Multiplicative.ofAdd v)} ∪ SemidirectProduct.inr '' T) :=
            kazhdanConstant_eberhardSabatiniGroup_ge_of_cayleySpectralGap hn v T

end

end Papers.arxiv_2602_13582
