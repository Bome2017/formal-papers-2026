module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel P. Byott, Edgar Jasko, "Magma
   Automorphisms and Quasi-Linear Cycle Sets", arXiv:2609.20028,
   https://arxiv.org/abs/2609.20028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20028.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card

/-!
# Submagmas and Generators of $\tau$-Groups

Formalization of Section 4 (Lemma 4.1, cyclic submagmas after Definition 4.3) and generator
uniqueness results used in Section 6.2 of Nigel P. Byott and Edgar Jasko, *Magma Automorphisms and
Quasi-Linear Cycle Sets* (`arXiv:2609.20028`), under standard Lean axioms.

## Main declarations

- `tauTildeSubgroup`: the subgroup $\langle \tau, \tilde{\tau} \rangle \le \mathrm{Sym}_0(A)$.
- `submagma_smul_mem`, `submagma_eq_biUnion_orbits`, `submagma_eq_bot_or_top_of_transitive`:
  Lemma 4.1(i), invariance of submagmas under $\langle \tau, \tilde{\tau} \rangle$ and the
  transitivity corollary.
- `submagmaPair`, `submagma_card_two_iff`: Lemma 4.1(ii), classification of submagmas of size $2$.
- `addSubgroupToSubmagma`, `addSubgroupToSubmagmaOfImage`: Lemma 4.1(iii), $\tau$-invariant
  additive subgroups are submagmas.
- `fixedPointsSubmagma`: Lemma 4.1(iv), fixed points of
  $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$.
- `orbitUnionSubmagma`: Lemma 4.1(v), $\tau$-invariant sets containing $0$ for
  $\tau \in \mathrm{Aut}_{\mathrm{gp}}(A)$.
- `closure_singleton_eq_top_of_no_proper_nontrivial`, `isCyclic_of_no_proper_nontrivial`:
  absence of proper nontrivial submagmas implies cyclicity.
- `PointedMagmaHom.ext_of_closure_eq_top`, `autMag_ext_of_closure_eq_top`,
  `closure_singleton_eq_of_mem_tauTildeSubgroup`, `isCyclic_iff_exists_orbitRep_generates`:
  uniqueness on generating sets and orbit-representative cyclicity tests.
-/

public section

namespace Papers.arxiv_2609_20028

/-! ### Homomorphism uniqueness on generating sets -/

section HomUniqueness

variable {X Y : Type*} {M : PointedMagma X} {N : PointedMagma Y}

/-- Two pointed magma homomorphisms that agree on a generating set of `M` are equal. -/
theorem PointedMagmaHom.ext_of_closure_eq_top {S : Set X}
    (hgen : Submagma.closure M S = ⊤) {f g : PointedMagmaHom M N}
    (heq : ∀ s ∈ S, f s = g s) : f = g := by
  ext x
  have hx : x ∈ Submagma.closure M S := hgen ▸ Submagma.mem_top x
  exact Submagma.closure_induction (p := fun y ↦ f y = g y) hx heq
    (by rw [f.map_zero, g.map_zero])
    (fun u v hu hv ↦ by rw [f.map_mul, g.map_mul, hu, hv])

/-- Two pointed magma homomorphisms that agree on a single generator of `M` are equal. -/
theorem PointedMagmaHom.ext_of_closure_singleton_eq_top {a : X}
    (hgen : Submagma.closure M {a} = ⊤) {f g : PointedMagmaHom M N}
    (heq : f a = g a) : f = g :=
  PointedMagmaHom.ext_of_closure_eq_top hgen fun _ hs ↦ by
    rw [Set.mem_singleton_iff.mp hs]; exact heq

/-- Two pointed magma isomorphisms that agree on a generating set of `M` are equal. -/
theorem PointedMagmaEquiv.ext_of_closure_eq_top {S : Set X}
    (hgen : Submagma.closure M S = ⊤) {e₁ e₂ : PointedMagmaEquiv M N}
    (heq : ∀ s ∈ S, e₁ s = e₂ s) : e₁ = e₂ := by
  have hhom : e₁.toHom = e₂.toHom := PointedMagmaHom.ext_of_closure_eq_top hgen fun s hs ↦ by
    simpa only [PointedMagmaEquiv.toHom_apply] using heq s hs
  ext x
  simpa only [PointedMagmaEquiv.toHom_apply] using DFunLike.congr_fun hhom x

end HomUniqueness

/-! ### Submagmas of $(A, \tau)$ (Lemma 4.1) -/

section TauSubmagmas

variable {A : Type*} [AddCommGroup A]

private theorem symo_inv_mem_of_mapsTo [Finite A] {S : Set A} {g : symo A}
    (hS : ∀ x ∈ S, g.1 x ∈ S) {a : A} (ha : a ∈ S) : g⁻¹.1 a ∈ S := by
  let f : S → S := fun y ↦ ⟨g.1 y.1, hS y.1 y.2⟩
  have hfinj : Function.Injective f := fun _ _ hy ↦
    Subtype.ext (g.1.injective (congrArg Subtype.val hy))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hfinj ⟨a, ha⟩
  have hval : g.1 y.1 = a := congrArg Subtype.val hy
  have hsymm : g⁻¹.1 a = y.1 := by rw [symo_inv_apply, ← hval, Equiv.symm_apply_apply]
  exact hsymm ▸ y.2

/-- Every submagma of $(A, \tau)$ contains $0$. -/
@[simp]
theorem submagma_zero_mem {τ : symo A} (B : Submagma (tauMagma τ)) : (0 : A) ∈ B := by
  simpa only [tauMagma_zero] using B.zero_mem

/-- In a $\tau$-group $(A, \tau)$, a submagma is nontrivial if and only if it is not `⊥`. -/
theorem submagma_isNontrivial_iff_ne_bot {τ : symo A} {B : Submagma (tauMagma τ)} :
    B.IsNontrivial ↔ B ≠ ⊥ := by
  rw [Submagma.isNontrivial_iff, tauMagma_zero, ← tauMagma_bot_carrier τ]
  exact SetLike.coe_injective.ne_iff

/-- The submagma of $(A, \tau)$ generated by $\{0\}$ is `⊥`. -/
@[simp]
theorem closure_singleton_zero (τ : symo A) :
    Submagma.closure (tauMagma τ) ({0} : Set A) = ⊥ :=
  le_antisymm (Submagma.closure_le.mpr (Set.singleton_subset_iff.mpr (submagma_zero_mem ⊥))) bot_le

/-- Two magma automorphisms of $(A, \tau)$ agreeing on a generating set are equal. -/
theorem autMag_ext_of_closure_eq_top {τ : symo A} {S : Set A}
    (hgen : Submagma.closure (tauMagma τ) S = ⊤) {σ₁ σ₂ : symo A}
    (h₁ : σ₁ ∈ autMag τ) (h₂ : σ₂ ∈ autMag τ)
    (heq : ∀ s ∈ S, σ₁.1 s = σ₂.1 s) : σ₁ = σ₂ := by
  have hequiv : autMagEquiv τ ⟨σ₁, h₁⟩ = autMagEquiv τ ⟨σ₂, h₂⟩ :=
    PointedMagmaEquiv.ext_of_closure_eq_top hgen fun s hs ↦ by
      simpa only [autMagEquiv_apply] using heq s hs
  ext a
  simpa only [autMagEquiv_apply] using DFunLike.congr_fun hequiv a

/-- Two magma automorphisms of $(A, \tau)$ agreeing on a single generator are equal. -/
theorem autMag_ext_of_closure_singleton_eq_top {τ : symo A} {a : A}
    (hgen : Submagma.closure (tauMagma τ) {a} = ⊤) {σ₁ σ₂ : symo A}
    (h₁ : σ₁ ∈ autMag τ) (h₂ : σ₂ ∈ autMag τ) (heq : σ₁.1 a = σ₂.1 a) : σ₁ = σ₂ :=
  autMag_ext_of_closure_eq_top hgen h₁ h₂ fun _ hs ↦ by
    rw [Set.mem_singleton_iff.mp hs]; exact heq

/-- The subgroup $\langle \tau, \tilde{\tau} \rangle \le \mathrm{Sym}_0(A)$ generated by $\tau$
and $\tilde{\tau}$. -/
def tauTildeSubgroup (τ : symo A) : Subgroup (symo A) :=
  Subgroup.closure {τ, tauTilde τ}

theorem tauTildeSubgroup_def (τ : symo A) :
    tauTildeSubgroup τ = Subgroup.closure {τ, tauTilde τ} := by rfl

/-- $\tau$ belongs to $\langle \tau, \tilde{\tau} \rangle$. -/
theorem tau_mem_tauTildeSubgroup (τ : symo A) : τ ∈ tauTildeSubgroup τ :=
  Subgroup.subset_closure (Set.mem_insert τ {tauTilde τ})

/-- $\tilde{\tau}$ belongs to $\langle \tau, \tilde{\tau} \rangle$. -/
theorem tauTilde_mem_tauTildeSubgroup (τ : symo A) : tauTilde τ ∈ tauTildeSubgroup τ :=
  Subgroup.subset_closure (Set.mem_insert_of_mem τ (Set.mem_singleton (tauTilde τ)))

/-- Every submagma of $(A, \tau)$ is closed under $\tau$, since $\tau(a) = 0 \cdot_\tau a$. -/
theorem submagma_tau_mem {τ : symo A} (B : Submagma (tauMagma τ)) {a : A} (ha : a ∈ B) :
    τ.1 a ∈ B := by
  simpa only [tauMagma_mul, tauMagma_zero, tauMul_zero_left] using B.mul_mem B.zero_mem ha

/-- Every submagma of $(A, \tau)$ is closed under $\tilde{\tau}$, since
$\tilde{\tau}(a) = a \cdot_\tau a$. -/
theorem submagma_tauTilde_mem {τ : symo A} (B : Submagma (tauMagma τ)) {a : A} (ha : a ∈ B) :
    (tauTilde τ).1 a ∈ B := by
  simpa only [tauMagma_mul, tauMul_self] using B.mul_mem ha ha

/-- Lemma 4.1(i): when $A$ is finite, every submagma of $(A, \tau)$ is invariant under the action
of the subgroup $\langle \tau, \tilde{\tau} \rangle \le \mathrm{Sym}_0(A)$. -/
theorem submagma_smul_mem [Finite A] {τ : symo A} (B : Submagma (tauMagma τ))
    {g : symo A} (hg : g ∈ tauTildeSubgroup τ) {a : A} (ha : a ∈ B) : g.1 a ∈ B := by
  have hall : ∀ x ∈ B, g.1 x ∈ B := by
    refine Subgroup.closure_induction (p := fun h _ ↦ ∀ x ∈ B, h.1 x ∈ B) ?_ ?_ ?_ ?_ hg
    · intro h hh x hx
      rcases Set.mem_insert_iff.mp hh with rfl | hmem
      · exact submagma_tau_mem B hx
      · rw [Set.mem_singleton_iff.mp hmem]
        exact submagma_tauTilde_mem B hx
    · intro x hx; simpa only [symo_one_apply] using hx
    · intro _ _ _ _ ih₁ ih₂ x hx; simpa only [symo_mul_apply] using ih₁ _ (ih₂ x hx)
    · intro _ _ ih x hx; exact symo_inv_mem_of_mapsTo ih hx
  exact hall a ha

/-- Lemma 4.1(i) (orbit-union form): when $A$ is finite, every submagma $B$ of $(A, \tau)$ is the
union of the $\langle \tau, \tilde{\tau} \rangle$-orbits of its elements. -/
theorem submagma_eq_biUnion_orbits [Finite A] {τ : symo A} (B : Submagma (tauMagma τ)) :
    (B : Set A) = ⋃ a ∈ (B : Set A), {b : A | ∃ g ∈ tauTildeSubgroup τ, g.1 a = b} := by
  ext b
  simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun hb ↦ ⟨b, hb, 1, (tauTildeSubgroup τ).one_mem, symo_one_apply b⟩,
    fun ⟨_, ha, _, hg, hga⟩ ↦ hga ▸ submagma_smul_mem B hg ha⟩

/-- Lemma 4.1(i) (transitivity corollary): when $A$ is finite and
$\langle \tau, \tilde{\tau} \rangle$ acts transitively on $A \setminus \{0\}$, the only submagmas
of $(A, \tau)$ are $\{0\}$ and $A$. -/
theorem submagma_eq_bot_or_top_of_transitive [Finite A] (τ : symo A)
    (htrans : ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ g ∈ tauTildeSubgroup τ, g.1 a = b)
    (B : Submagma (tauMagma τ)) : B = ⊥ ∨ B = ⊤ := by
  by_cases hbot : B = ⊥
  · exact Or.inl hbot
  · right
    have hnt : (B : Set A) ≠ {0} := by
      have h1 := submagma_isNontrivial_iff_ne_bot.mpr hbot
      rwa [Submagma.isNontrivial_iff, tauMagma_zero] at h1
    have hex : ∃ a ∈ B, a ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hnt
      ext x
      simp only [SetLike.mem_coe, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ hnone x hx, fun hx ↦ hx ▸ submagma_zero_mem B⟩
    obtain ⟨a, haB, ha0⟩ := hex
    ext b
    simp only [Submagma.mem_top, iff_true]
    by_cases hb0 : b = 0
    · exact hb0 ▸ submagma_zero_mem B
    · obtain ⟨g, hg, hga⟩ := htrans a b ha0 hb0
      exact hga ▸ submagma_smul_mem B hg haB

/-- Explicit constructor for a two-element submagma $\{0, a\}$ when $\tau(a) = \tilde{\tau}(a) = a$
(Lemma 4.1(ii)). -/
def submagmaPair (τ : symo A) (a : A) (hτ : τ.1 a = a) (hτt : (tauTilde τ).1 a = a) :
    Submagma (tauMagma τ) where
  carrier := {0, a}
  zero_mem' := by rw [tauMagma_zero]; exact Set.mem_insert 0 {a}
  mul_mem' {u v} hu hv := by
    rcases Set.mem_insert_iff.mp hu with rfl | hu'
    · rcases Set.mem_insert_iff.mp hv with rfl | hv'
      · rw [tauMagma_mul, tauMul_zero_right]; exact Set.mem_insert 0 {a}
      · rw [Set.mem_singleton_iff.mp hv', tauMagma_mul, tauMul_zero_left, hτ]
        exact Set.mem_insert_of_mem 0 (Set.mem_singleton a)
    · rw [Set.mem_singleton_iff.mp hu']
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
      · rw [tauMagma_mul, tauMul_zero_right]; exact Set.mem_insert 0 {a}
      · rw [Set.mem_singleton_iff.mp hv', tauMagma_mul, tauMul_self, hτt]
        exact Set.mem_insert_of_mem 0 (Set.mem_singleton a)

@[simp]
theorem coe_submagmaPair (τ : symo A) (a : A) (hτ : τ.1 a = a) (hτt : (tauTilde τ).1 a = a) :
    (submagmaPair τ a hτ hτt : Set A) = {0, a} := by rfl

@[simp]
theorem mem_submagmaPair (τ : symo A) (a : A) (hτ : τ.1 a = a) (hτt : (tauTilde τ).1 a = a)
    {x : A} : x ∈ submagmaPair τ a hτ hτt ↔ x = 0 ∨ x = a := by
  change x ∈ ({0, a} : Set A) ↔ x = 0 ∨ x = a
  simp

private theorem symo_eq_self_of_mem_pair {g : symo A} {a : A} (ha0 : a ≠ 0)
    (hmem : g.1 a ∈ ({0, a} : Set A)) : g.1 a = a := by
  rcases Set.mem_insert_iff.mp hmem with h0 | ha
  · exact absurd (g.1.injective (h0.trans (symo_apply_zero g).symm)) ha0
  · exact Set.mem_singleton_iff.mp ha

/-- Lemma 4.1(ii): the submagmas of $(A, \tau)$ of cardinality $2$ are precisely the sets
$\{0, a\}$ with $a \neq 0$ and $\tau(a) = \tilde{\tau}(a) = a$. -/
theorem submagma_card_two_iff (τ : symo A) (B : Submagma (tauMagma τ)) :
    Nat.card B = 2 ↔
      ∃ a : A, a ≠ 0 ∧ (B : Set A) = {0, a} ∧ τ.1 a = a ∧ (tauTilde τ).1 a = a := by
  constructor
  · intro hcard
    have hncard : (B : Set A).ncard = 2 := (Nat.card_coe_set_eq (B : Set A)).symm.trans hcard
    obtain ⟨x, y, hxy, hBxy⟩ := Set.ncard_eq_two.mp hncard
    have h0mem : (0 : A) ∈ ({x, y} : Set A) := hBxy ▸ submagma_zero_mem B
    have hpair : ∃ a : A, a ≠ 0 ∧ (B : Set A) = {0, a} := by
      rcases Set.mem_insert_iff.mp h0mem with h0x | h0y
      · exact ⟨y, fun hy0 ↦ hxy (h0x.symm.trans hy0.symm), by rw [hBxy, h0x]⟩
      · have h0y' : 0 = y := Set.mem_singleton_iff.mp h0y
        exact ⟨x, fun hx0 ↦ hxy (hx0.trans h0y'), by rw [hBxy, ← h0y', Set.pair_comm]⟩
    obtain ⟨a, ha0, hBa⟩ := hpair
    have haB : a ∈ B := by
      rw [← SetLike.mem_coe, hBa]
      exact Set.mem_insert_of_mem 0 (Set.mem_singleton a)
    exact ⟨a, ha0, hBa,
      symo_eq_self_of_mem_pair ha0 (hBa ▸ submagma_tau_mem B haB),
      symo_eq_self_of_mem_pair ha0 (hBa ▸ submagma_tauTilde_mem B haB)⟩
  · rintro ⟨a, ha0, hBa, _, _⟩
    change Nat.card (B : Set A) = 2
    rw [Nat.card_coe_set_eq, hBa, Set.ncard_pair ha0.symm]

/-- Lemma 4.1(iii): an additive subgroup $H \le A$ invariant under $\tau$ is a submagma of
$(A, \tau)$. -/
def addSubgroupToSubmagma (τ : symo A) (H : AddSubgroup A) (hH : ∀ a ∈ H, τ.1 a ∈ H) :
    Submagma (tauMagma τ) where
  carrier := (H : Set A)
  zero_mem' := by rw [tauMagma_zero]; exact H.zero_mem
  mul_mem' {u v} hu hv := by
    simp only [tauMagma_mul, tauMul_apply]
    exact H.sub_mem (hH (v - u) (H.sub_mem hv hu)) (hH (-u) (H.neg_mem hu))

@[simp]
theorem coe_addSubgroupToSubmagma (τ : symo A) (H : AddSubgroup A) (hH : ∀ a ∈ H, τ.1 a ∈ H) :
    (addSubgroupToSubmagma τ H hH : Set A) = (H : Set A) := by rfl

@[simp]
theorem mem_addSubgroupToSubmagma (τ : symo A) (H : AddSubgroup A) (hH : ∀ a ∈ H, τ.1 a ∈ H)
    {x : A} : x ∈ addSubgroupToSubmagma τ H hH ↔ x ∈ H := Iff.rfl

/-- Lemma 4.1(iii) (image form): an additive subgroup $H \le A$ satisfying $\tau(H) = H$ is a
submagma of $(A, \tau)$. -/
def addSubgroupToSubmagmaOfImage (τ : symo A) (H : AddSubgroup A)
    (hH : τ.1 '' (H : Set A) = (H : Set A)) : Submagma (tauMagma τ) :=
  addSubgroupToSubmagma τ H fun a ha ↦ by
    have hmem : τ.1 a ∈ τ.1 '' (H : Set A) := ⟨a, ha, rfl⟩
    rwa [hH] at hmem

@[simp]
theorem coe_addSubgroupToSubmagmaOfImage (τ : symo A) (H : AddSubgroup A)
    (hH : τ.1 '' (H : Set A) = (H : Set A)) :
    (addSubgroupToSubmagmaOfImage τ H hH : Set A) = (H : Set A) := by rfl

@[simp]
theorem mem_addSubgroupToSubmagmaOfImage (τ : symo A) (H : AddSubgroup A)
    (hH : τ.1 '' (H : Set A) = (H : Set A)) {x : A} :
    x ∈ addSubgroupToSubmagmaOfImage τ H hH ↔ x ∈ H := Iff.rfl

/-- For a finite abelian group $A$ and an additive subgroup $H \le A$, $\tau(H) = H$ holds if and
only if $\tau(a) \in H$ for all $a \in H$. -/
theorem image_addSubgroup_eq_self_iff [Finite A] (τ : symo A) (H : AddSubgroup A) :
    τ.1 '' (H : Set A) = (H : Set A) ↔ ∀ a ∈ H, τ.1 a ∈ H := by
  constructor
  · intro h a ha
    have hmem : τ.1 a ∈ τ.1 '' (H : Set A) := ⟨a, ha, rfl⟩
    rwa [h] at hmem
  · intro h
    ext b
    refine ⟨fun ⟨a, ha, hba⟩ ↦ hba ▸ h a ha, fun hb ↦ ?_⟩
    exact ⟨τ⁻¹.1 b, symo_inv_mem_of_mapsTo h hb, by rw [symo_inv_apply, Equiv.apply_symm_apply]⟩

/-- Lemma 4.1(iv): if $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$, then the set of fixed
points $\mathrm{Fix}(\sigma) = \{a \in A : \sigma(a) = a\}$ is a submagma of $(A, \tau)$. -/
def fixedPointsSubmagma (τ : symo A) {σ : symo A} (hσ : σ ∈ autMag τ) :
    Submagma (tauMagma τ) where
  carrier := Function.fixedPoints σ.1
  zero_mem' := by rw [tauMagma_zero]; exact symo_apply_zero σ
  mul_mem' {u v} hu hv := by
    rw [tauMagma_mul]
    change σ.1 (tauMul τ u v) = tauMul τ u v
    rw [mem_autMag_iff.mp hσ u v, hu, hv]

@[simp]
theorem coe_fixedPointsSubmagma (τ : symo A) {σ : symo A} (hσ : σ ∈ autMag τ) :
    (fixedPointsSubmagma τ hσ : Set A) = Function.fixedPoints σ.1 := by rfl

@[simp]
theorem mem_fixedPointsSubmagma (τ : symo A) {σ : symo A} (hσ : σ ∈ autMag τ) {x : A} :
    x ∈ fixedPointsSubmagma τ hσ ↔ σ.1 x = x := Iff.rfl

/-- When $\tau \in \mathrm{Aut}_{\mathrm{gp}}(A)$, the $\tau$-group multiplication simplifies to
$a \cdot_\tau b = \tau(b)$. -/
theorem tauMul_of_mem_addAutSubgroup {τ : symo A} (hτ : τ ∈ addAutSubgroup A) (a b : A) :
    tauMul τ a b = τ.1 b := by
  rw [tauMul_apply, addAutSubgroup_map_sub hτ, addAutSubgroup_map_neg hτ, sub_neg_eq_add,
    sub_add_cancel]

/-- Lemma 4.1(v): if $\tau \in \mathrm{Aut}_{\mathrm{gp}}(A)$ and $S \subseteq A$ contains $0$
and is $\tau$-invariant (in particular, any union of $\tau$-orbits containing $0$), then $S$ is a
submagma of $(A, \tau)$. -/
def orbitUnionSubmagma (τ : symo A) (hτ : τ ∈ addAutSubgroup A) (S : Set A)
    (h0 : (0 : A) ∈ S) (hS : ∀ a ∈ S, τ.1 a ∈ S) : Submagma (tauMagma τ) where
  carrier := S
  zero_mem' := by rw [tauMagma_zero]; exact h0
  mul_mem' {u v} _ hv := by
    rw [tauMagma_mul, tauMul_of_mem_addAutSubgroup hτ u v]
    exact hS v hv

@[simp]
theorem coe_orbitUnionSubmagma (τ : symo A) (hτ : τ ∈ addAutSubgroup A) (S : Set A)
    (h0 : (0 : A) ∈ S) (hS : ∀ a ∈ S, τ.1 a ∈ S) :
    (orbitUnionSubmagma τ hτ S h0 hS : Set A) = S := by rfl

@[simp]
theorem mem_orbitUnionSubmagma (τ : symo A) (hτ : τ ∈ addAutSubgroup A) (S : Set A)
    (h0 : (0 : A) ∈ S) (hS : ∀ a ∈ S, τ.1 a ∈ S) {x : A} :
    x ∈ orbitUnionSubmagma τ hτ S h0 hS ↔ x ∈ S := Iff.rfl

/-! ### Cyclicity and orbit representatives (Section 4 & Section 6.2) -/

/-- A $\tau$-group $(A, \tau)$ has no proper nontrivial submagmas if and only if every submagma is
`⊥` or `⊤`. -/
theorem no_proper_nontrivial_iff (τ : symo A) :
    (∀ B : Submagma (tauMagma τ), ¬ (B.IsProper ∧ B.IsNontrivial)) ↔
      ∀ B : Submagma (tauMagma τ), B = ⊥ ∨ B = ⊤ := by
  simp only [Submagma.isProper_iff, submagma_isNontrivial_iff_ne_bot]
  constructor
  · intro h B
    by_cases hbot : B = ⊥
    · exact Or.inl hbot
    · by_cases htop : B = ⊤
      · exact Or.inr htop
      · exact absurd ⟨htop, hbot⟩ (h B)
  · rintro h B ⟨hprop, hnt⟩
    rcases h B with rfl | rfl
    · exact hnt rfl
    · exact hprop rfl

/-- If $(A, \tau)$ has no proper nontrivial submagmas, then every nonzero element generates the
full magma $(A, \tau)$ (Section 4, after Definition 4.3). -/
theorem closure_singleton_eq_top_of_no_proper_nontrivial (τ : symo A)
    (h : ∀ B : Submagma (tauMagma τ), B = ⊥ ∨ B = ⊤) {a : A} (ha : a ≠ 0) :
    Submagma.closure (tauMagma τ) {a} = ⊤ := by
  rcases h (Submagma.closure (tauMagma τ) {a}) with hbot | htop
  · exfalso
    have hmem : a ∈ (⊥ : Submagma (tauMagma τ)) :=
      hbot ▸ Submagma.subset_closure (tauMagma τ) {a} (Set.mem_singleton a)
    exact ha (Set.mem_singleton_iff.mp (tauMagma_bot_carrier τ ▸ hmem))
  · exact htop

/-- If $A$ is nontrivial and $(A, \tau)$ has no proper nontrivial submagmas, then $(A, \tau)$ is
cyclic (Section 4, after Definition 4.3). -/
theorem isCyclic_of_no_proper_nontrivial [Nontrivial A] (τ : symo A)
    (h : ∀ B : Submagma (tauMagma τ), B = ⊥ ∨ B = ⊤) : (tauMagma τ).IsCyclic := by
  rw [PointedMagma.isCyclic_iff]
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact ⟨a, closure_singleton_eq_top_of_no_proper_nontrivial τ h ha⟩

/-- If $A$ is finite and nontrivial and $\langle \tau, \tilde{\tau} \rangle$ acts transitively on
$A \setminus \{0\}$, then $(A, \tau)$ is cyclic. -/
theorem isCyclic_of_transitive [Finite A] [Nontrivial A] (τ : symo A)
    (htrans : ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ g ∈ tauTildeSubgroup τ, g.1 a = b) :
    (tauMagma τ).IsCyclic :=
  isCyclic_of_no_proper_nontrivial τ (submagma_eq_bot_or_top_of_transitive τ htrans)

/-- Elements in the same $\langle \tau, \tilde{\tau} \rangle$-orbit generate the same cyclic
submagma of $(A, \tau)$ (Section 6.2, consequence of Lemma 4.1(i)). -/
theorem closure_singleton_eq_of_mem_tauTildeSubgroup [Finite A] (τ : symo A)
    {g : symo A} (hg : g ∈ tauTildeSubgroup τ) (a : A) :
    Submagma.closure (tauMagma τ) {g.1 a} = Submagma.closure (tauMagma τ) {a} := by
  apply le_antisymm
  · rw [Submagma.closure_le, Set.singleton_subset_iff]
    exact submagma_smul_mem _ hg (Submagma.subset_closure (tauMagma τ) {a} (Set.mem_singleton a))
  · rw [Submagma.closure_le, Set.singleton_subset_iff]
    have hinv : g⁻¹.1 (g.1 a) ∈ Submagma.closure (tauMagma τ) {g.1 a} :=
      submagma_smul_mem (Submagma.closure (tauMagma τ) {g.1 a})
        ((tauTildeSubgroup τ).inv_mem hg)
        (Submagma.subset_closure (tauMagma τ) {g.1 a} (Set.mem_singleton (g.1 a)))
    rw [symo_inv_apply, Equiv.symm_apply_apply] at hinv
    exact hinv

/-- For finite $A$, $(A, \tau)$ is cyclic if and only if some representative from a transversal
$T$ of the $\langle \tau, \tilde{\tau} \rangle$-orbits generates $(A, \tau)$ (Section 6.2). -/
theorem isCyclic_iff_exists_orbitRep_generates [Finite A] (τ : symo A) {T : Set A}
    (hT : ∀ a : A, ∃ t ∈ T, ∃ g ∈ tauTildeSubgroup τ, g.1 t = a) :
    (tauMagma τ).IsCyclic ↔ ∃ t ∈ T, Submagma.closure (tauMagma τ) {t} = ⊤ := by
  rw [PointedMagma.isCyclic_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨t, htT, g, hg, rfl⟩ := hT a
    exact ⟨t, htT, by rwa [← closure_singleton_eq_of_mem_tauTildeSubgroup τ hg t]⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

/-- For finite nontrivial $A$, $(A, \tau)$ is cyclic if and only if some representative from a
transversal $T$ of the nonzero $\langle \tau, \tilde{\tau} \rangle$-orbits generates $(A, \tau)$. -/
theorem isCyclic_iff_exists_nonzero_orbitRep_generates [Finite A] [Nontrivial A] (τ : symo A)
    {T : Set A} (hT : ∀ a : A, a ≠ 0 → ∃ t ∈ T, ∃ g ∈ tauTildeSubgroup τ, g.1 t = a) :
    (tauMagma τ).IsCyclic ↔ ∃ t ∈ T, Submagma.closure (tauMagma τ) {t} = ⊤ := by
  rw [PointedMagma.isCyclic_iff]
  constructor
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [closure_singleton_zero] at ha
      obtain ⟨b, hb⟩ := exists_ne (0 : A)
      exact hb (Set.mem_singleton_iff.mp (tauMagma_bot_carrier τ ▸ (ha.symm ▸ Submagma.mem_top b)))
    obtain ⟨t, htT, g, hg, rfl⟩ := hT a ha0
    exact ⟨t, htT, by rwa [← closure_singleton_eq_of_mem_tauTildeSubgroup τ hg t]⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

end TauSubmagmas

end Papers.arxiv_2609_20028
