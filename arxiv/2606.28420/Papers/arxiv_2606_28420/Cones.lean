module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.AffineMonoid.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Convex.Cone.LatticePoints

import PaperLib.Algebra.AffineMonoid.Gordan
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Integer Cones and Monoid-Induced Partial Orders

This module formalizes the canonical coordinate embeddings, rational and real spanning cones,
integer cones $\mathcal{C}(L)$, and monoid-induced partial orders $\le_M$ from Section 2
(`sec:Preli`) of *A note on strong affine semigroups* (`arXiv:2606.28420`).

## Main declarations

- `natToReal`, `natToRat`, `natToInt`: canonical coordinate embeddings from `Fin p → ℕ`.
- `realCone`, `ratCone`, `intCone`: spanning cones and the integer cone $\mathcal{C}(L)$,
  with rational-cone equivalence, finite generation, and saturation properties.
- `leMonoid`: the monoid-induced partial order $x \le_M y \iff \exists m \in M, x + m = y$.

## Source correspondence

- `Strong_arXiv.tex`, Section 2, lines 95–100.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

/-! ### Canonical Embeddings and Integer Cones -/

section EmbeddingsAndCones

/-- Canonical additive embedding `(Fin p → ℕ) →+ (Fin p → ℝ)`. -/
def natToReal (p : ℕ) : (Fin p → ℕ) →+ (Fin p → ℝ) where
  toFun x i := (x i : ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [Nat.cast_add]

theorem natToReal_def (p : ℕ) :
    natToReal p =
      { toFun := fun x i ↦ (x i : ℝ)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp [Nat.cast_add] } := by rfl

@[simp]
lemma natToReal_apply (p : ℕ) (x : Fin p → ℕ) (i : Fin p) :
    natToReal p x i = (x i : ℝ) := by rfl

theorem natToReal_injective (p : ℕ) : Injective (natToReal p) := fun _ _ h ↦
  funext fun i ↦ Nat.cast_injective (congrFun h i)

/-- Canonical additive embedding `(Fin p → ℕ) →+ (Fin p → ℚ)`. -/
def natToRat (p : ℕ) : (Fin p → ℕ) →+ (Fin p → ℚ) where
  toFun x i := (x i : ℚ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [Nat.cast_add]

theorem natToRat_def (p : ℕ) :
    natToRat p =
      { toFun := fun x i ↦ (x i : ℚ)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp [Nat.cast_add] } := by rfl

@[simp]
lemma natToRat_apply (p : ℕ) (x : Fin p → ℕ) (i : Fin p) :
    natToRat p x i = (x i : ℚ) := by rfl

theorem natToRat_injective (p : ℕ) : Injective (natToRat p) := fun _ _ h ↦
  funext fun i ↦ Nat.cast_injective (congrFun h i)

/-- Canonical additive embedding `(Fin p → ℕ) →+ (Fin p → ℤ)`. -/
def natToInt (p : ℕ) : (Fin p → ℕ) →+ (Fin p → ℤ) where
  toFun x i := (x i : ℤ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [Nat.cast_add]

theorem natToInt_def (p : ℕ) :
    natToInt p =
      { toFun := fun x i ↦ (x i : ℤ)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp [Nat.cast_add] } := by rfl

@[simp]
lemma natToInt_apply (p : ℕ) (x : Fin p → ℕ) (i : Fin p) :
    natToInt p x i = (x i : ℤ) := by rfl

theorem natToInt_injective (p : ℕ) : Injective (natToInt p) := fun _ _ h ↦
  funext fun i ↦ Nat.cast_injective (congrFun h i)

/-- The pointed `ℝ`-cone spanned by a set `L ⊆ Fin p → ℕ`. -/
noncomputable def realCone {p : ℕ} (L : Set (Fin p → ℕ)) : PointedCone ℝ (Fin p → ℝ) :=
  PointedCone.hull ℝ (natToReal p '' L)

theorem realCone_def {p : ℕ} (L : Set (Fin p → ℕ)) :
    realCone L = PointedCone.hull ℝ (natToReal p '' L) := by rfl

lemma subset_realCone_image {p : ℕ} (L : Set (Fin p → ℕ)) :
    natToReal p '' L ⊆ (realCone L : Set (Fin p → ℝ)) := by
  rw [realCone_def]
  exact PointedCone.subset_hull

theorem realCone_mono {p : ℕ} {L₁ L₂ : Set (Fin p → ℕ)} (h : L₁ ⊆ L₂) :
    realCone L₁ ≤ realCone L₂ := by
  rw [realCone_def, realCone_def]
  exact Submodule.span_mono (Set.image_mono h)

theorem realCone_fg {p : ℕ} {L : Set (Fin p → ℕ)} (hL : L.Finite) : (realCone L).FG := by
  classical
  exact ⟨hL.toFinset.image (natToReal p), by
    rw [realCone_def, Finset.coe_image, Set.Finite.coe_toFinset]⟩

/-- The pointed `ℚ`-cone spanned by a set `L ⊆ Fin p → ℕ`. -/
noncomputable def ratCone {p : ℕ} (L : Set (Fin p → ℕ)) : PointedCone ℚ (Fin p → ℚ) :=
  PointedCone.hull ℚ (natToRat p '' L)

theorem ratCone_def {p : ℕ} (L : Set (Fin p → ℕ)) :
    ratCone L = PointedCone.hull ℚ (natToRat p '' L) := by rfl

lemma subset_ratCone_image {p : ℕ} (L : Set (Fin p → ℕ)) :
    natToRat p '' L ⊆ (ratCone L : Set (Fin p → ℚ)) := by
  rw [ratCone_def]
  exact PointedCone.subset_hull

theorem ratCone_mono {p : ℕ} {L₁ L₂ : Set (Fin p → ℕ)} (h : L₁ ⊆ L₂) :
    ratCone L₁ ≤ ratCone L₂ := by
  rw [ratCone_def, ratCone_def]
  exact Submodule.span_mono (Set.image_mono h)

theorem ratCone_fg {p : ℕ} {L : Set (Fin p → ℕ)} (hL : L.Finite) : (ratCone L).FG := by
  classical
  exact ⟨hL.toFinset.image (natToRat p), by
    rw [ratCone_def, Finset.coe_image, Set.Finite.coe_toFinset]⟩

/-- A `ℚ`-cone of nonnegative coordinate vectors is salient. -/
theorem ratCone_salient {p : ℕ} (L : Set (Fin p → ℕ)) :
    ((ratCone L : ConvexCone ℚ (Fin p → ℚ))).Salient := by
  intro x hx hx0 hnx
  have hnonneg : ∀ y ∈ ratCone L, ∀ i : Fin p, 0 ≤ y i := by
    intro y hy
    rw [ratCone_def] at hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, _, rfl⟩ := hv
      intro i
      simp [Nat.cast_nonneg]
    | zero => intro i; simp
    | add _ _ _ _ ha hb => intro i; exact add_nonneg (ha i) (hb i)
    | smul c _ _ ha =>
      intro i
      rw [← Nonneg.coe_smul]
      exact mul_nonneg c.2 (ha i)
  apply hx0
  ext i
  have h1 := hnonneg x hx i
  have h2 := hnonneg (-x) hnx i
  simp only [Pi.zero_apply]
  simp only [Pi.neg_apply] at h2
  linarith

/-- The integer cone $\mathcal{C}(L) = \mathrm{cone}_{\mathbb{R}_{\ge 0}}(L) \cap \mathbb{N}^p$
represented as lattice points of `realCone L`. -/
noncomputable def intCone {p : ℕ} (L : Set (Fin p → ℕ)) : AddSubmonoid (Fin p → ℕ) :=
  (realCone L).latticePoints (natToReal p)

theorem intCone_def {p : ℕ} (L : Set (Fin p → ℕ)) :
    intCone L = (realCone L).latticePoints (natToReal p) := by rfl

@[simp]
lemma mem_intCone_iff {p : ℕ} {L : Set (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ intCone L ↔ natToReal p x ∈ realCone L := by
  rw [intCone_def, PointedCone.mem_latticePoints]

theorem subset_intCone {p : ℕ} {L : Set (Fin p → ℕ)} :
    L ⊆ (intCone L : Set (Fin p → ℕ)) := fun _ hx ↦ by
  rw [SetLike.mem_coe, mem_intCone_iff, realCone_def]
  exact PointedCone.subset_hull ⟨_, hx, rfl⟩

theorem closure_le_intCone {p : ℕ} (L : Set (Fin p → ℕ)) :
    AddSubmonoid.closure L ≤ intCone L :=
  AddSubmonoid.closure_le.mpr subset_intCone

theorem intCone_mono {p : ℕ} {L₁ L₂ : Set (Fin p → ℕ)} (h : L₁ ⊆ L₂) :
    intCone L₁ ≤ intCone L₂ := by
  rw [intCone_def, intCone_def]
  exact PointedCone.latticePoints_mono (realCone_mono h) (natToReal p)

@[simp]
theorem realCone_closure {p : ℕ} (L : Set (Fin p → ℕ)) :
    realCone (AddSubmonoid.closure L : Set (Fin p → ℕ)) = realCone L := by
  refine le_antisymm ?_ (realCone_mono AddSubmonoid.subset_closure)
  rw [realCone_def, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact subset_realCone_image L ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact (realCone L).add_mem hy hz

@[simp]
theorem ratCone_closure {p : ℕ} (L : Set (Fin p → ℕ)) :
    ratCone (AddSubmonoid.closure L : Set (Fin p → ℕ)) = ratCone L := by
  refine le_antisymm ?_ (ratCone_mono AddSubmonoid.subset_closure)
  rw [ratCone_def, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact subset_ratCone_image L ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact (ratCone L).add_mem hy hz

@[simp]
theorem intCone_closure {p : ℕ} (L : Set (Fin p → ℕ)) :
    intCone (AddSubmonoid.closure L : Set (Fin p → ℕ)) = intCone L := by
  ext x
  rw [mem_intCone_iff, mem_intCone_iff, realCone_closure]

private lemma ratCone_cast_mem_realCone {p : ℕ} {L : Set (Fin p → ℕ)} {q : Fin p → ℚ}
    (hq : q ∈ ratCone L) : (fun i ↦ (q i : ℝ)) ∈ realCone L := by
  rw [ratCone_def] at hq
  induction hq using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, rfl⟩ := hv
    exact subset_realCone_image L ⟨l, hl, by ext i; simp⟩
  | zero =>
    convert (realCone L).zero_mem using 1
    ext i
    simp
  | add a b _ _ ha hb =>
    convert (realCone L).add_mem ha hb using 1
    ext i
    simp
  | smul c a _ ha =>
    rw [← Nonneg.coe_smul]
    have hc : (0 : ℝ) ≤ (c.1 : ℝ) := Rat.cast_nonneg.mpr c.2
    have hsm : (fun i ↦ ((c.1 * a i : ℚ) : ℝ)) =
        (⟨(c.1 : ℝ), hc⟩ : Nonneg ℝ) • (fun i ↦ (a i : ℝ)) := by
      ext i
      simp
    exact hsm ▸ (realCone L).smul_mem hc ha

private lemma mem_realCone_finite_imp_mem_ratCone {p : ℕ} {F : Finset (Fin p → ℕ)}
    {x : Fin p → ℕ} (hx : natToReal p x ∈ realCone (F : Set (Fin p → ℕ))) :
    natToRat p x ∈ ratCone (F : Set (Fin p → ℕ)) := by
  by_contra hnot
  obtain ⟨φ, hφ_nn, hφ_lt⟩ :=
    (ratCone_fg F.finite_toSet).exists_cone_dual_nonneg_and_lt_zero hnot
  let φℝ : Module.Dual ℝ (Fin p → ℝ) :=
    { toFun := fun v ↦ ∑ i : Fin p, v i * (φ (Pi.single i 1) : ℝ)
      map_add' := fun u v ↦ by
        simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hφℝ_rat : ∀ q : Fin p → ℚ, φℝ (fun i ↦ (q i : ℝ)) = (φ q : ℝ) := by
    intro q
    dsimp only [φℝ, LinearMap.coe_mk, AddHom.coe_mk]
    have hq_eq : q = ∑ i : Fin p, q i • Pi.single i (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hq_eq, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    push_cast
    rfl
  have hφℝ_realCone : ∀ z ∈ realCone (F : Set (Fin p → ℕ)), 0 ≤ φℝ z := by
    intro z hz
    rw [realCone_def] at hz
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, hl, rfl⟩ := hv
      have hrat : natToReal p l = fun i ↦ ((natToRat p l i : ℚ) : ℝ) := by
        ext i; simp
      rw [hrat, hφℝ_rat]
      exact Rat.cast_nonneg.mpr (hφ_nn _ (subset_ratCone_image _ ⟨l, hl, rfl⟩))
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
    | smul c _ _ ha =>
      rw [← Nonneg.coe_smul, map_smul, smul_eq_mul]
      exact mul_nonneg c.2 ha
  have hx_rat : natToReal p x = fun i ↦ ((natToRat p x i : ℚ) : ℝ) := by
    ext i; simp
  have hpos := hφℝ_realCone (natToReal p x) hx
  rw [hx_rat, hφℝ_rat] at hpos
  exact not_lt_of_ge hpos (by exact_mod_cast hφ_lt)

/-- Membership in `intCone L` is equivalent to membership in the rational cone `ratCone L`. -/
theorem mem_intCone_iff_mem_ratCone {p : ℕ} {L : Set (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ intCone L ↔ natToRat p x ∈ ratCone L := by
  classical
  constructor
  · intro hx
    rw [mem_intCone_iff, realCone_def] at hx
    obtain ⟨F, hFL, hmem⟩ := Submodule.mem_span_finite_of_mem_span hx
    let G : Finset (Fin p → ℕ) := F.preimage (natToReal p) (natToReal_injective p).injOn
    have hGF : (natToReal p '' (G : Set (Fin p → ℕ))) = (F : Set (Fin p → ℝ)) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, G, Finset.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hv
        obtain ⟨a, _, rfl⟩ := hFL hv
        exact ⟨a, hv, rfl⟩
    have hGL : (G : Set (Fin p → ℕ)) ⊆ L := by
      intro a ha
      have haF : natToReal p a ∈ (F : Set (Fin p → ℝ)) := Finset.mem_preimage.mp ha
      obtain ⟨b, hbL, hba⟩ := hFL haF
      rwa [← natToReal_injective p hba]
    have hxG : natToReal p x ∈ realCone (G : Set (Fin p → ℕ)) := by
      rw [realCone_def, hGF]
      exact hmem
    exact ratCone_mono hGL (mem_realCone_finite_imp_mem_ratCone hxG)
  · intro hx
    rw [mem_intCone_iff]
    have hcast : natToReal p x = fun i ↦ ((natToRat p x i : ℚ) : ℝ) := by
      ext i; simp
    rw [hcast]
    exact ratCone_cast_mem_realCone hx

theorem intCone_eq_ratCone_latticePoints {p : ℕ} (L : Set (Fin p → ℕ)) :
    intCone L = (ratCone L).latticePoints (natToRat p) := by
  ext x
  simp only [PointedCone.mem_latticePoints, mem_intCone_iff_mem_ratCone]

theorem mem_intCone_iff_exists_pos_nsmul {p : ℕ} {L : Set (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ intCone L ↔ ∃ N : ℕ, 0 < N ∧ N • x ∈ AddSubmonoid.closure L := by
  classical
  rw [mem_intCone_iff_mem_ratCone, ratCone_def]
  constructor
  · intro hx
    obtain ⟨c, hcsupp, hcsum⟩ := Submodule.mem_span_set.mp hx
    let D : ℕ := ∏ v ∈ c.support, (c v : ℚ).den
    have hD_pos : 0 < D := Finset.prod_pos fun v _ ↦ (c v : ℚ).den_pos
    have hex : ∀ v ∈ c.support,
        ∃ l ∈ L, ∃ k : ℕ, natToRat p l = v ∧ (D : ℚ) * (c v : ℚ) = k := by
      intro v hv
      obtain ⟨l, hlL, hlv⟩ := hcsupp hv
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun u ↦ (c u : ℚ).den) hv
      refine ⟨l, hlL, (c v : ℚ).num.toNat * m, hlv, ?_⟩
      have hnum : ((c v : ℚ).num.toNat : ℚ) = (c v : ℚ).num := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (c v).2)
      have hD_eq : (D : ℚ) = ((c v : ℚ).den : ℚ) * m := by exact_mod_cast hm
      calc
        (D : ℚ) * (c v : ℚ)
            = (((c v : ℚ).den : ℚ) * m) * (c v : ℚ) := by rw [hD_eq]
        _ = ((c v : ℚ) * ((c v : ℚ).den : ℚ)) * m := by ring
        _ = (c v : ℚ).num * m := by rw [Rat.mul_den_eq_num]
        _ = ((c v : ℚ).num.toNat : ℚ) * m := by rw [hnum]
        _ = (((c v : ℚ).num.toNat * m : ℕ) : ℚ) := by push_cast; rfl
    choose! l hlL k hlv hDk using hex
    let s : Fin p → ℕ := ∑ v ∈ c.support, k v • l v
    have hs_mem : s ∈ AddSubmonoid.closure L := (AddSubmonoid.closure L).sum_mem fun v hv ↦
      (AddSubmonoid.closure L).nsmul_mem (AddSubmonoid.subset_closure (hlL v hv)) (k v)
    have hrat_eq : natToRat p (D • x) = natToRat p s := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← hcsum, Finsupp.sum, Finset.smul_sum]
      dsimp only [s]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [map_nsmul, hlv v hv, ← Nonneg.coe_smul, smul_smul, hDk v hv, Nat.cast_smul_eq_nsmul]
    exact ⟨D, hD_pos, (natToRat_injective p hrat_eq) ▸ hs_mem⟩
  · rintro ⟨N, hN, hNx⟩
    have hNx_rat : natToRat p (N • x) ∈ PointedCone.hull ℚ (natToRat p '' L) := by
      rw [← ratCone_def, ← ratCone_closure L]
      exact subset_ratCone_image _ ⟨N • x, hNx, rfl⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hNx_rat
    exact (PointedCone.hull ℚ (natToRat p '' L)).smul_mem_iff (by exact_mod_cast hN) |>.mp hNx_rat

theorem nsmul_mem_intCone_iff {p : ℕ} {L : Set (Fin p → ℕ)} {k : ℕ} (hk : 0 < k)
    {x : Fin p → ℕ} : k • x ∈ intCone L ↔ x ∈ intCone L := by
  rw [intCone_eq_ratCone_latticePoints]
  exact (ratCone L).nsmul_mem_latticePoints_iff (natToRat p) hk x

theorem fg_intCone {p : ℕ} {L : Set (Fin p → ℕ)} (hL : L.Finite) : (intCone L).FG := by
  classical
  rw [intCone_eq_ratCone_latticePoints, ratCone_def, ← Set.Finite.coe_toFinset hL,
    ← Finset.coe_image]
  exact PointedCone.fg_latticePoints_hull_finset (hL.toFinset.image (natToRat p)) (natToRat p)

theorem isAffineAddMonoid_intCone {p : ℕ} {L : Set (Fin p → ℕ)} (hL : L.Finite) :
    IsAffineAddMonoid (intCone L) :=
  (fg_intCone hL).isAffineAddMonoid

theorem intCone_le_of_subset_intCone {p : ℕ} {L K : Set (Fin p → ℕ)}
    (h : L ⊆ (intCone K : Set (Fin p → ℕ))) : intCone L ≤ intCone K := by
  intro x hx
  rw [mem_intCone_iff_exists_pos_nsmul] at hx ⊢
  obtain ⟨N, hN, hNx⟩ := hx
  have hNxK : N • x ∈ intCone K := (AddSubmonoid.closure_le.mpr h) hNx
  rw [mem_intCone_iff_exists_pos_nsmul] at hNxK
  obtain ⟨M, hM, hMNx⟩ := hNxK
  refine ⟨M * N, Nat.mul_pos hM hN, ?_⟩
  rw [mul_comm M N, mul_nsmul]
  exact hMNx

end EmbeddingsAndCones

/-! ### Monoid-Induced Partial Order -/

section MonoidOrder

/-- Partial order induced by an additive submonoid `M ≤ Fin p → ℕ`:
`leMonoid M x y` holds iff `∃ m ∈ M, x + m = y` (avoiding truncated `ℕ`-subtraction). -/
def leMonoid {p : ℕ} (M : AddSubmonoid (Fin p → ℕ)) (x y : Fin p → ℕ) : Prop :=
  ∃ m ∈ M, x + m = y

theorem leMonoid_def {p : ℕ} (M : AddSubmonoid (Fin p → ℕ)) (x y : Fin p → ℕ) :
    leMonoid M x y = (∃ m ∈ M, x + m = y) := by rfl

lemma leMonoid_iff {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ} :
    leMonoid M x y ↔ ∃ m ∈ M, x + m = y := by rfl

theorem leMonoid_iff_le_and_sub_mem {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ} :
    leMonoid M x y ↔ x ≤ y ∧ y - x ∈ M := by
  rw [leMonoid_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨fun i ↦ Nat.le_add_right (x i) (m i), ?_⟩
    convert hm using 1
    ext i
    simp
  · rintro ⟨hle, hsub⟩
    refine ⟨y - x, hsub, ?_⟩
    ext i
    exact Nat.add_sub_cancel' (hle i)

theorem leMonoid_iff_int_sub_mem {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ} :
    leMonoid M x y ↔ ∃ m ∈ M, natToInt p y - natToInt p x = natToInt p m := by
  rw [leMonoid_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m, hm, ?_⟩
    rw [map_add, add_sub_cancel_left]
  · rintro ⟨m, hm, heq⟩
    refine ⟨m, hm, natToInt_injective p ?_⟩
    rw [map_add, ← heq, add_sub_cancel]

theorem leMonoid_refl {p : ℕ} (M : AddSubmonoid (Fin p → ℕ)) (x : Fin p → ℕ) :
    leMonoid M x x :=
  leMonoid_iff.mpr ⟨0, M.zero_mem, add_zero x⟩

theorem leMonoid_trans {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x y z : Fin p → ℕ}
    (hxy : leMonoid M x y) (hyz : leMonoid M y z) : leMonoid M x z := by
  rw [leMonoid_iff] at hxy hyz ⊢
  obtain ⟨m₁, hm₁, rfl⟩ := hxy
  obtain ⟨m₂, hm₂, rfl⟩ := hyz
  exact ⟨m₁ + m₂, M.add_mem hm₁ hm₂, (add_assoc x m₁ m₂).symm⟩

theorem leMonoid_le {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ}
    (h : leMonoid M x y) : x ≤ y :=
  (leMonoid_iff_le_and_sub_mem.mp h).1

theorem leMonoid_antisymm {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ}
    (hxy : leMonoid M x y) (hyx : leMonoid M y x) : x = y :=
  le_antisymm (leMonoid_le hxy) (leMonoid_le hyx)

theorem leMonoid_mono {p : ℕ} {M₁ M₂ : AddSubmonoid (Fin p → ℕ)} (hle : M₁ ≤ M₂)
    {x y : Fin p → ℕ} (h : leMonoid M₁ x y) : leMonoid M₂ x y := by
  rw [leMonoid_iff] at h ⊢
  obtain ⟨m, hm, rfl⟩ := h
  exact ⟨m, hle hm, rfl⟩

theorem leMonoid_add_left {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ}
    (z : Fin p → ℕ) (h : leMonoid M x y) : leMonoid M (z + x) (z + y) := by
  rw [leMonoid_iff] at h ⊢
  obtain ⟨m, hm, rfl⟩ := h
  exact ⟨m, hm, add_assoc z x m⟩

theorem leMonoid_add_right {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ}
    (z : Fin p → ℕ) (h : leMonoid M x y) : leMonoid M (x + z) (y + z) := by
  rw [leMonoid_iff] at h ⊢
  obtain ⟨m, hm, rfl⟩ := h
  exact ⟨m, hm, (add_right_comm x m z).symm⟩

@[simp]
theorem leMonoid_zero_left_iff {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    leMonoid M 0 x ↔ x ∈ M := by
  simp [leMonoid_iff]

@[simp]
theorem leMonoid_zero_right_iff {p : ℕ} {M : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    leMonoid M x 0 ↔ x = 0 := by
  rw [leMonoid_iff]
  constructor
  · rintro ⟨m, _, h⟩
    ext i
    exact (Nat.add_eq_zero_iff.mp (congrFun h i)).1
  · rintro rfl
    exact ⟨0, M.zero_mem, add_zero 0⟩

end MonoidOrder

end Papers.arxiv_2606_28420
