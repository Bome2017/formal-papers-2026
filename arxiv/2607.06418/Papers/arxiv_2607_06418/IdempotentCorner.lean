module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Lie and Jordan
   Isomorphisms of Algebras of Triangular Matrices over Associative Rings", arXiv:2607.06418,
   https://arxiv.org/abs/2607.06418v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Idempotent Peirce Corner Algebras $hR$ (`arXiv:2607.06418`, §2)

Specializes Mathlib's `IsIdempotentElem.Corner` and TauCeti's corner $\Phi$-algebra structure to
central idempotents $h \in \Phi$ acting on an associative unital $\Phi$-algebra $R$ via
$e = \mathrm{algebraMap}\ \Phi\ R\ h$, providing the unital corner $\Phi$-algebra $hR = eRe$ with
identity $h \cdot 1_R$, the orthogonal projection $r \mapsto h \cdot r$, the Peirce decomposition
$r = h r + (1 - h) r$, and unit lifting $(hR)^\times \to R^\times$ via $u \mapsto u + (1 - h)$.

## Main declarations

- `Papers.arxiv_2607_06418.IdempotentCorner`: canonical Peirce corner $\Phi$-algebra
  `(hh.map (algebraMap Φ R)).Corner`.
- `Papers.arxiv_2607_06418.IdempotentCorner.proj`: orthogonal projection $r \mapsto h \cdot r$.
- `Papers.arxiv_2607_06418.IdempotentCorner.peirce_decomp`: Peirce decomposition
  $r = h r + (1 - h) r$.
- `Papers.arxiv_2607_06418.IdempotentCorner.toRingUnit`: embedding $(hR)^\times \to R^\times$
  via $u \mapsto u + (1 - h)$.

## Source correspondence

Corresponds to `Lie_and_Jordan_triang_matrices.tex`
(`arXiv:2607.06418`), Section 2 (Theorems 1–2) and Sections 3–4 (Lemmas 2–3, 5–6).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06418

section IdempotentCorner

variable (Φ : Type*) [CommRing Φ] (R : Type*) [Ring R] [Algebra Φ R]

/-- For an idempotent $h \in \Phi$, the canonical unital corner $\Phi$-algebra $hR = eRe$
(where $e = \mathrm{algebraMap}\ \Phi\ R\ h$) with multiplicative identity $h \cdot 1_R$. -/
def IdempotentCorner (h : Φ) (hh : IsIdempotentElem h) : Type _ :=
  (hh.map (algebraMap Φ R)).Corner

variable {Φ R}

namespace IdempotentCorner

variable {h : Φ} {hh : IsIdempotentElem h}

instance : Ring (IdempotentCorner Φ R h hh) :=
  inferInstanceAs (Ring (hh.map (algebraMap Φ R)).Corner)

instance : SMul Φ (IdempotentCorner Φ R h hh) :=
  inferInstanceAs (SMul Φ (hh.map (algebraMap Φ R)).Corner)

instance : Module Φ (IdempotentCorner Φ R h hh) :=
  inferInstanceAs (Module Φ (hh.map (algebraMap Φ R)).Corner)

instance : Algebra Φ (IdempotentCorner Φ R h hh) :=
  inferInstanceAs (Algebra Φ (hh.map (algebraMap Φ R)).Corner)

/-- Underlying element of `R` in the corner $hR$. -/
def val (x : IdempotentCorner Φ R h hh) : R :=
  Subtype.val x

/-- Construct an element of $hR$ from $r \in R$ satisfying $h \cdot r = r$. -/
def mk (r : R) (hr : algebraMap Φ R h * r = r) : IdempotentCorner Φ R h hh :=
  ⟨r, (Subsemigroup.mem_corner_iff (hh.map (algebraMap Φ R))).mpr
    ⟨hr, by rw [← Algebra.commutes, hr]⟩⟩

@[simp]
theorem val_mk (r : R) (hr : algebraMap Φ R h * r = r) : (mk (hh := hh) r hr).val = r :=
  rfl

@[ext]
theorem ext {x y : IdempotentCorner Φ R h hh} (hxy : x.val = y.val) : x = y :=
  Subtype.ext hxy

/-- Left invariance `algebraMap Φ R h * x.val = x.val`. -/
theorem mul_val (x : IdempotentCorner Φ R h hh) : algebraMap Φ R h * x.val = x.val :=
  (hh.map (algebraMap Φ R)).mul_corner_val x

/-- Right invariance `x.val * algebraMap Φ R h = x.val`. -/
theorem val_mul_one (x : IdempotentCorner Φ R h hh) : x.val * algebraMap Φ R h = x.val :=
  (hh.map (algebraMap Φ R)).corner_val_mul x

@[simp] theorem val_zero : (0 : IdempotentCorner Φ R h hh).val = 0 := rfl
@[simp] theorem val_one : (1 : IdempotentCorner Φ R h hh).val = algebraMap Φ R h := rfl
@[simp] theorem val_add (x y : IdempotentCorner Φ R h hh) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : IdempotentCorner Φ R h hh) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : IdempotentCorner Φ R h hh) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_mul (x y : IdempotentCorner Φ R h hh) : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_smul (c : Φ) (x : IdempotentCorner Φ R h hh) : (c • x).val = c • x.val := rfl

theorem val_sum {ι : Type*} (S : Finset ι) (f : ι → IdempotentCorner Φ R h hh) :
    (∑ i ∈ S, f i).val = ∑ i ∈ S, (f i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem val_algebraMap (c : Φ) :
    (algebraMap Φ (IdempotentCorner Φ R h hh) c).val = c • algebraMap Φ R h :=
  rfl

/-- Orthogonal projection $r \mapsto h \cdot r$ from $R$ into $hR$ via corner compression. -/
def proj (r : R) : IdempotentCorner Φ R h hh :=
  (hh.map (algebraMap Φ R)).compress r

@[simp]
theorem val_proj (r : R) : (proj (hh := hh) r).val = algebraMap Φ R h * r := by
  dsimp [proj, val]
  rw [IsIdempotentElem.val_compress, mul_assoc, ← Algebra.commutes h r,
    ← mul_assoc, ← map_mul, hh.eq]

@[simp]
theorem proj_val (x : IdempotentCorner Φ R h hh) : proj (hh := hh) x.val = x :=
  (hh.map (algebraMap Φ R)).compress_val x

/-- Peirce decomposition $r = h r + (1 - h) r$ for an idempotent $h \in \Phi$. -/
theorem peirce_decomp (r : R) :
    (proj (hh := hh) r).val + (proj (hh := hh.one_sub) r).val = r := by
  simp only [val_proj, map_sub, map_one, sub_mul, one_mul, add_sub_cancel]

/-- Convert a unit of the corner ring $hR$ into a unit $u + (1 - h) \in R^\times$. -/
def toRingUnit (u : (IdempotentCorner Φ R h hh)ˣ) : Rˣ where
  val := u.1.val + algebraMap Φ R (1 - h)
  inv := u⁻¹.1.val + algebraMap Φ R (1 - h)
  val_inv := by
    have huv : u.1.val * u⁻¹.1.val = algebraMap Φ R h := by
      have h0 : (u.1 * u⁻¹.1).val = algebraMap Φ R h := by simp
      rwa [val_mul] at h0
    have h1 : u.1.val * algebraMap Φ R (1 - h) = 0 := by
      rw [map_sub, map_one, mul_sub, mul_one, u.1.val_mul_one, sub_self]
    have h2 : algebraMap Φ R (1 - h) * u⁻¹.1.val = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul, u⁻¹.1.mul_val, sub_self]
    calc
      (u.1.val + algebraMap Φ R (1 - h)) * (u⁻¹.1.val + algebraMap Φ R (1 - h))
          = u.1.val * u⁻¹.1.val + u.1.val * algebraMap Φ R (1 - h) +
              algebraMap Φ R (1 - h) * u⁻¹.1.val +
              algebraMap Φ R (1 - h) * algebraMap Φ R (1 - h) := by
            rw [add_mul, mul_add, mul_add]; simp only [add_assoc]
      _ = algebraMap Φ R h + 0 + 0 + algebraMap Φ R (1 - h) := by
            rw [huv, h1, h2, ← map_mul, hh.one_sub.eq]
      _ = 1 := by simp [map_sub]
  inv_val := by
    have hvu : u⁻¹.1.val * u.1.val = algebraMap Φ R h := by
      have h0 : (u⁻¹.1 * u.1).val = algebraMap Φ R h := by simp
      rwa [val_mul] at h0
    have h1 : u⁻¹.1.val * algebraMap Φ R (1 - h) = 0 := by
      rw [map_sub, map_one, mul_sub, mul_one, u⁻¹.1.val_mul_one, sub_self]
    have h2 : algebraMap Φ R (1 - h) * u.1.val = 0 := by
      rw [map_sub, map_one, sub_mul, one_mul, u.1.mul_val, sub_self]
    calc
      (u⁻¹.1.val + algebraMap Φ R (1 - h)) * (u.1.val + algebraMap Φ R (1 - h))
          = u⁻¹.1.val * u.1.val + u⁻¹.1.val * algebraMap Φ R (1 - h) +
              algebraMap Φ R (1 - h) * u.1.val +
              algebraMap Φ R (1 - h) * algebraMap Φ R (1 - h) := by
            rw [add_mul, mul_add, mul_add]; simp only [add_assoc]
      _ = algebraMap Φ R h + 0 + 0 + algebraMap Φ R (1 - h) := by
            rw [hvu, h1, h2, ← map_mul, hh.one_sub.eq]
      _ = 1 := by simp [map_sub]

@[simp]
theorem val_toRingUnit (u : (IdempotentCorner Φ R h hh)ˣ) :
    ((toRingUnit u : Rˣ) : R) = u.1.val + algebraMap Φ R (1 - h) :=
  rfl

end IdempotentCorner

end IdempotentCorner

end Papers.arxiv_2607_06418
