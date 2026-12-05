module

public import PaperLib.Algebra.Semiring.Flat
public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis
public import Papers.arxiv_2610_23478.ZeroExtension

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Flatness Criterion, Varieties `F` and `D_N`, and Component Decomposition (§6.3)

Section 6.3 of `arXiv:2610.23478`: `flat16Axioms` (`eq:path-flat-identity`), Jackson–Ren–Zhao
Lemma 2.1 (`isFlatSemiring_of_subdirectlyIrreducible_flat16`), varieties `F` and `D_N` (local
finiteness and `≤ 2^(r + r^2 + r^3) + 1` bound), and `lem:path-components` (`ω`, `e`, partition
`S = {∞, ω, e} ∪̇ A ∪̇ B ∪̇ C ∪̇ R`, `eq:path-edge-equivalence`, `⇝`, and no-triple case).
-/

@[expose] public section
universe u
namespace Papers.arxiv_2610_23478
open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory
/-! ### Sixteen-Identity Flatness Basis and Jackson–Ren–Zhao Lemma 2.1 -/
section Flat16AndJRZ22

/-- Optional left/right context multiplication `wrapCtx cx1 cx2 x₁ x₂ u`. -/
def wrapCtx {S : Type*} [Mul S] (cx1 cx2 : Bool) (x₁ x₂ u : S) : S :=
  let left := if cx1 then x₁ * u else u; if cx2 then left * x₂ else left
theorem wrapCtx_def {S : Type*} [Mul S] (cx1 cx2 : Bool) (x₁ x₂ u : S) :
    wrapCtx cx1 cx2 x₁ x₂ u =
      (if cx2 then (if cx1 then x₁ * u else u) * x₂ else if cx1 then x₁ * u else u) := rfl
@[simp] theorem wrapCtx_false_false {S : Type*} [Mul S] (x₁ x₂ u : S) :
    wrapCtx false false x₁ x₂ u = u := rfl
theorem wrapCtx_add {S : Type*} [Distrib S] (cx1 cx2 : Bool) (x₁ x₂ a b : S) :
    wrapCtx cx1 cx2 x₁ x₂ (a + b) = wrapCtx cx1 cx2 x₁ x₂ a + wrapCtx cx1 cx2 x₁ x₂ b := by
  cases cx1 <;> cases cx2 <;> simp [wrapCtx, left_distrib, right_distrib]
theorem wrapCtx_mul_left {S : Type*} [Semigroup S] (cx1 cx2 : Bool) (x₁ x₂ c a : S) :
    wrapCtx cx1 cx2 x₁ x₂ (c * a) = wrapCtx true cx2 (if cx1 then x₁ * c else c) x₂ a := by
  cases cx1 <;> cases cx2 <;> simp [wrapCtx, mul_assoc]
theorem wrapCtx_mul_right {S : Type*} [Semigroup S] (cx1 cx2 : Bool) (x₁ x₂ a c : S) :
    wrapCtx cx1 cx2 x₁ x₂ (a * c) = wrapCtx cx1 true x₁ (if cx2 then c * x₂ else c) a := by
  cases cx1 <;> cases cx2 <;> simp [wrapCtx, mul_assoc]
theorem wrapCtx_mono {S : Type*} [AddIdempSemiring S] (cx1 cx2 : Bool) (x₁ x₂ : S)
    {a b : S} (h : natLE a b) : natLE (wrapCtx cx1 cx2 x₁ x₂ a) (wrapCtx cx1 cx2 x₁ x₂ b) := by
  rw [natLE_iff] at h ⊢; rw [← wrapCtx_add, h]

/-- Syntactic optional context wrapping over `addIdempSemiring.Term (Fin 6)`. -/
def wrapCtxTerm (cx1 cx2 : Bool) (x₁ x₂ u : addIdempSemiring.Term (Fin 6)) :
    addIdempSemiring.Term (Fin 6) :=
  let left := if cx1 then mulTerm x₁ u else u; if cx2 then mulTerm left x₂ else left
@[simp] theorem realize_wrapCtxTerm {S : Type*} [Add S] [Mul S] [addIdempSemiring.Structure S]
    [CompatibleAddIdempSemiring S] (cx1 cx2 : Bool) (x₁ x₂ u : addIdempSemiring.Term (Fin 6))
    (v : Fin 6 → S) :
    (wrapCtxTerm cx1 cx2 x₁ x₂ u).realize v =
      wrapCtx cx1 cx2 (x₁.realize v) (x₂.realize v) (u.realize v) := by
  cases cx1 <;> cases cx2 <;> simp [wrapCtxTerm, wrapCtx]

/-- Single instance of `eq:path-flat-identity` indexed by four context presence flags. -/
def flat16Eq (cx1 cx2 cy1 cy2 : Bool) : addIdempSemiring.FinEquation :=
  let tail := addTerm (wrapCtxTerm cy1 cy2 (.var 4) (.var 5) (.var 0))
    (wrapCtxTerm cy1 cy2 (.var 4) (.var 5) (.var 1))
  ⟨6, addTerm (wrapCtxTerm cx1 cx2 (.var 2) (.var 3) (.var 0)) tail,
      addTerm (wrapCtxTerm cx1 cx2 (.var 2) (.var 3) (.var 1)) tail⟩
/-- The 16 identities `eq:path-flat-identity` axiomatizing the variety of flat ai-semirings. -/
def flat16Axioms : Finset addIdempSemiring.FinEquation :=
  (Finset.univ : Finset (Bool × Bool × Bool × Bool)).image fun c ↦
    flat16Eq c.1 c.2.1 c.2.2.1 c.2.2.2
theorem flat16Eq_mem_flat16Axioms (cx1 cx2 cy1 cy2 : Bool) :
    flat16Eq cx1 cx2 cy1 cy2 ∈ flat16Axioms :=
  Finset.mem_image.mpr ⟨(cx1, cx2, cy1, cy2), Finset.mem_univ _, rfl⟩

/-- Semantic characterization of `flat16Axioms` on any `AddIdempSemiring`. -/
theorem satisfies_flat16Axioms_iff {S : Type*} [AddIdempSemiring S] :
    (∀ e ∈ flat16Axioms, SatisfiesEquation S e.2.1 e.2.2) ↔
      ∀ (cx1 cx2 cy1 cy2 : Bool) (u v x₁ x₂ y₁ y₂ : S),
        wrapCtx cx1 cx2 x₁ x₂ u + wrapCtx cy1 cy2 y₁ y₂ u + wrapCtx cy1 cy2 y₁ y₂ v =
          wrapCtx cx1 cx2 x₁ x₂ v + wrapCtx cy1 cy2 y₁ y₂ u + wrapCtx cy1 cy2 y₁ y₂ v := by
  refine ⟨fun h cx1 cx2 cy1 cy2 u v x₁ x₂ y₁ y₂ ↦ by
      simpa [flat16Eq, add_assoc] using
        h _ (flat16Eq_mem_flat16Axioms cx1 cx2 cy1 cy2) ![u, v, x₁, x₂, y₁, y₂],
    fun h e he ↦ ?_⟩
  rcases Finset.mem_image.mp he with ⟨⟨cx1, cx2, cy1, cy2⟩, _, rfl⟩
  intro val; dsimp only [flat16Eq] at val ⊢
  simpa [← add_assoc] using h cx1 cx2 cy1 cy2 (val 0) (val 1) (val 2) (val 3) (val 4) (val 5)

/-- Every flat ai-semiring satisfies all 16 identities in `flat16Axioms`. -/
theorem satisfies_flat16Axioms_of_isFlatSemiring {S : Type*} [AddIdempSemiring S]
    [IsFlatSemiring S] : ∀ e ∈ flat16Axioms, SatisfiesEquation S e.2.1 e.2.2 := by
  rw [satisfies_flat16Axioms_iff]; intro cx1 cx2 cy1 cy2 u v x₁ x₂ y₁ y₂
  by_cases heq : wrapCtx cy1 cy2 y₁ y₂ u = wrapCtx cy1 cy2 y₁ y₂ v
  · by_cases hne : wrapCtx cy1 cy2 y₁ y₂ u = flatZero S
    · rw [hne, heq.symm.trans hne, add_flatZero, add_flatZero]
    · have hleft : (if cy1 then y₁ * u else u) = (if cy1 then y₁ * v else v) ∧
          (if cy1 then y₁ * u else u) ≠ flatZero S := by
        cases cy2; exacts [⟨heq, hne⟩, ⟨mul_right_cancel_of_ne_flatZero heq hne,
          fun h0 ↦ hne (by simp [wrapCtx, h0, flatZero_mul])⟩]
      have hcancel : u = v := by
        cases cy1; exacts [hleft.1, mul_left_cancel_of_ne_flatZero hleft.1 hleft.2]
      subst hcancel; rfl
  · rw [add_assoc, add_eq_flatZero_of_ne heq, add_flatZero, add_assoc,
      add_eq_flatZero_of_ne heq, add_flatZero]

/-- Downward-context congruence `θ_d` used in Jackson–Ren–Zhao Lemma 2.1. -/
def downCtxCongr {S : Type*} [AddIdempSemiring S] (d : S) : addIdempSemiring.Congruence S where
  r a b := ∀ (cx1 cx2 : Bool) (x₁ x₂ : S),
    natLE (wrapCtx cx1 cx2 x₁ x₂ a) d ↔ natLE (wrapCtx cx1 cx2 x₁ x₂ b) d
  iseqv := ⟨fun _ _ _ _ _ ↦ Iff.rfl, fun h c1 c2 x1 x2 ↦ (h c1 c2 x1 x2).symm,
    fun h1 h2 c1 c2 x1 x2 ↦ (h1 c1 c2 x1 x2).trans (h2 c1 c2 x1 x2)⟩
  fun_equiv' := fun {_} f {x y} hxy cx1 cx2 x₁ x₂ ↦ by
    cases f with
    | add =>
      change natLE (wrapCtx _ _ _ _ (x 0 + x 1)) d ↔ natLE (wrapCtx _ _ _ _ (y 0 + y 1)) d
      simp only [wrapCtx_add, add_natLE_iff]
      exact and_congr (hxy 0 cx1 cx2 x₁ x₂) (hxy 1 cx1 cx2 x₁ x₂)
    | mul =>
      change natLE (wrapCtx _ _ _ _ (x 0 * x 1)) d ↔ natLE (wrapCtx _ _ _ _ (y 0 * y 1)) d
      rw [wrapCtx_mul_right, hxy 0 cx1 true x₁ (if cx2 then x 1 * x₂ else x 1),
        ← wrapCtx_mul_right, wrapCtx_mul_left, hxy 1 true cx2 (if cx1 then x₁ * y 0 else y 0) x₂,
        ← wrapCtx_mul_left]
@[simp] theorem downCtxCongr_rel {S : Type*} [AddIdempSemiring S] (d a b : S) :
    downCtxCongr d a b ↔ ∀ (cx1 cx2 : Bool) (x₁ x₂ : S),
      natLE (wrapCtx cx1 cx2 x₁ x₂ a) d ↔ natLE (wrapCtx cx1 cx2 x₁ x₂ b) d := Iff.rfl

/-- **Jackson–Ren–Zhao (2022) Lemma 2.1**: every subdirectly irreducible ai-semiring
satisfying `flat16Axioms` is a flat semiring. -/
theorem isFlatSemiring_of_subdirectlyIrreducible_flat16 {S : Type u} [AddIdempSemiring S]
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S)
    (h16 : ∀ e ∈ flat16Axioms, SatisfiesEquation S e.2.1 e.2.2) : IsFlatSemiring S := by
  classical
  have h16_sem := satisfies_flat16Axioms_iff.mp h16
  have hsInf : sInf (Set.range (downCtxCongr (S := S))) = ⊥ := by
    rw [sInf_range]; ext a b; rw [Congruence.iInf_rel, Congruence.bot_rel]
    exact ⟨fun h ↦ natLE_antisymm ((h b false false b b).mpr (natLE_refl b))
      ((h a false false a a).mp (natLE_refl a)), fun h d ↦ h ▸ (downCtxCongr d).refl a⟩
  obtain ⟨d₀, hd₀⟩ := (_root_.isCompletelyMeetIrred_iff.mp (isSubdirectlyIrreducible_iff.mp hsi))
    (Set.range downCtxCongr) hsInf
  have htop_pair (a b c : S) (hab : a ≠ b) : natLE c (a + b) := by_contra fun hnot ↦ by
    have hnc : ¬ downCtxCongr d₀ (a + b) (a + b + c) := by
      rw [hd₀, Congruence.bot_rel]; exact fun h ↦ hnot (by rw [natLE_iff, add_comm]; exact h.symm)
    rw [downCtxCongr_rel] at hnc; push Not at hnc; obtain ⟨dx1, dx2, x₁, x₂, hdiff⟩ := hnc
    have hzd : natLE (wrapCtx dx1 dx2 x₁ x₂ a) d₀ ∧ natLE (wrapCtx dx1 dx2 x₁ x₂ b) d₀ := by
      rw [← add_natLE_iff, ← wrapCtx_add]
      exact hdiff.elim (·.1) fun ⟨hz, hw⟩ ↦
        (hz (natLE_trans (wrapCtx_mono dx1 dx2 x₁ x₂ (natLE_add_left _ _)) hw)).elim
    have hcab : downCtxCongr d₀ a b := fun cy1 cy2 y₁ y₂ ↦ by
      have heq := h16_sem cy1 cy2 dx1 dx2 a b y₁ y₂ x₁ x₂; have htl := add_natLE_iff.mpr hzd
      exact ⟨fun ha ↦ by
          have hL := add_natLE_iff.mpr ⟨ha, htl⟩; rw [← add_assoc, heq] at hL
          exact natLE_trans (natLE_add_left _ _) (natLE_trans (natLE_add_left _ _) hL),
        fun hb ↦ by
          have hR := add_natLE_iff.mpr ⟨hb, htl⟩; rw [← add_assoc, ← heq] at hR
          exact natLE_trans (natLE_add_left _ _) (natLE_trans (natLE_add_left _ _) hR)⟩
    rw [hd₀, Congruence.bot_rel] at hcab; exact hab hcab
  obtain ⟨a₀, b₀, hab₀⟩ := hsi.nontrivial.exists_pair_ne; let z := a₀ + b₀
  have hle_z (c : S) : natLE c z := htop_pair a₀ b₀ c hab₀
  have hadd_z (a b : S) (hab : a ≠ b) : a + b = z :=
    natLE_antisymm (hle_z _) (htop_pair a b z hab)
  refine ⟨hsi.nontrivial, z, fun c ↦ ⟨?_, ?_⟩, hadd_z⟩
  · by_cases hd : ∃ a b : S, a ≠ b ∧ a * c ≠ b * c
    · obtain ⟨a, b, hab, hacb⟩ := hd
      rw [show z * c = (a + b) * c by rw [hadd_z a b hab], right_distrib, hadd_z _ _ hacb]
    · push Not at hd
      have hc : (z * c) * c = z * c := if h : z * c = z then h.symm ▸ h else hd _ _ h
      have hsq := h16_sem false false false true z (z * c) z z z c
      simp only [wrapCtx, Bool.false_eq_true, ↓reduceIte, hc, add_assoc, add_self] at hsq
      rw [add_comm z, natLE_iff.mp (hle_z (z * c))] at hsq; exact hsq.symm
  · by_cases hd : ∃ a b : S, a ≠ b ∧ c * a ≠ c * b
    · obtain ⟨a, b, hab, hcab⟩ := hd
      rw [show c * z = c * (a + b) by rw [hadd_z a b hab], left_distrib, hadd_z _ _ hcab]
    · push Not at hd
      have hc : c * (c * z) = c * z := if h : c * z = z then h.symm ▸ h else hd _ _ h
      have hsq := h16_sem false false true false z (c * z) z z c z
      simp only [wrapCtx, Bool.false_eq_true, ↓reduceIte, hc, add_assoc, add_self] at hsq
      rw [add_comm z, natLE_iff.mp (hle_z (c * z))] at hsq; exact hsq.symm
end Flat16AndJRZ22

/-! ### Ambient Variety `F`, Bounded-Path Varieties `D_N`, and Local Finiteness -/

section VarietiesFAndDN

/-- Three-factor multiplication term `(t₁ * t₂) * t₃`. -/
def mul3Term {α : Type*} (t₁ t₂ t₃ : addIdempSemiring.Term α) : addIdempSemiring.Term α :=
  mulTerm (mulTerm t₁ t₂) t₃
@[simp] theorem realize_mul3Term {S α : Type*} [Add S] [Mul S] [addIdempSemiring.Structure S]
    [CompatibleAddIdempSemiring S] (t₁ t₂ t₃ : addIdempSemiring.Term α) (v : α → S) :
    (mul3Term t₁ t₂ t₃).realize v = t₁.realize v * t₂.realize v * t₃.realize v := by
  simp [mul3Term]
/-- Base identities `eq:path-base-F`: `x^3 ≈ y^3`, `x + x^3 ≈ x^3`, `x^2 ≈ x^3`, `x^4 ≈ x^3`,
`xyzt ≈ x^3`. -/
def pathBaseFAxioms : Finset addIdempSemiring.FinEquation :=
  { ⟨2, powSuccTerm (.var 0) 2, powSuccTerm (.var 1) 2⟩,
    ⟨1, addTerm (.var 0) (powSuccTerm (.var 0) 2), powSuccTerm (.var 0) 2⟩,
    ⟨1, powSuccTerm (.var 0) 1, powSuccTerm (.var 0) 2⟩,
    ⟨1, powSuccTerm (.var 0) 3, powSuccTerm (.var 0) 2⟩,
    ⟨4, mulTerm (mul3Term (.var 0) (.var 1) (.var 2)) (.var 3), powSuccTerm (.var 0) 2⟩ }
/-- Identity `eq:path-M`: `xyz + uvw ≈ xyz + uvw + xvz`. -/
def pathMAxiom : addIdempSemiring.FinEquation :=
  let xyz := mul3Term (.var 0) (.var 1) (.var 2); let uvw := mul3Term (.var 3) (.var 4) (.var 5)
  ⟨6, addTerm xyz uvw, addTerm (addTerm xyz uvw) (mul3Term (.var 0) (.var 4) (.var 2))⟩
/-- Left and right identities of `eq:path-E`: `xyz + yt ≈ k^3` and `xyz + ty ≈ k^3`. -/
def pathEAxioms : Finset addIdempSemiring.FinEquation :=
  let xyz := mul3Term (.var 0) (.var 1) (.var 2); let kappa := powSuccTerm (.var 4) 2
  { ⟨5, addTerm xyz (mulTerm (.var 1) (.var 3)), kappa⟩,
    ⟨5, addTerm xyz (mulTerm (.var 3) (.var 1)), kappa⟩ }
/-- Single instance of `eq:path-V`: `w + w' + ab ≈ k^3`. -/
def pathVEq (leftA leftB : Bool) : addIdempSemiring.FinEquation :=
  let w := if leftA then mul3Term (.var 0) (.var 1) (.var 2)
    else mul3Term (.var 2) (.var 1) (.var 0)
  let w' := if leftB then mul3Term (.var 3) (.var 1) (.var 4)
    else mul3Term (.var 4) (.var 1) (.var 3)
  ⟨6, addTerm (addTerm w w') (mulTerm (.var 0) (.var 3)), powSuccTerm (.var 5) 2⟩
/-- The four identities of `eq:path-V`. -/
def pathVAxioms : Finset addIdempSemiring.FinEquation :=
  (Finset.univ : Finset (Bool × Bool)).image fun p ↦ pathVEq p.1 p.2
/-- Single instance of `eq:path-P`: `w + ab + bd ≈ k^3` or `w + db + ba ≈ k^3`. -/
def pathPEq (leftA fwd : Bool) : addIdempSemiring.FinEquation :=
  let w := if leftA then mul3Term (.var 0) (.var 1) (.var 2)
    else mul3Term (.var 2) (.var 1) (.var 0)
  let e1 := if fwd then mulTerm (.var 0) (.var 3) else mulTerm (.var 4) (.var 3)
  let e2 := if fwd then mulTerm (.var 3) (.var 4) else mulTerm (.var 3) (.var 0)
  ⟨6, addTerm (addTerm w e1) e2, powSuccTerm (.var 5) 2⟩
/-- The four identities of `eq:path-P`. -/
def pathPAxioms : Finset addIdempSemiring.FinEquation :=
  (Finset.univ : Finset (Bool × Bool)).image fun p ↦ pathPEq p.1 p.2
/-- Identity `eq:path-Z`: `xy + yz + zt ≈ k^3`. -/
def pathZAxiom : addIdempSemiring.FinEquation :=
  ⟨5, addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 2)))
    (mulTerm (.var 2) (.var 3)), powSuccTerm (.var 4) 2⟩
/-- All non-ai-semiring defining identities of `F`. -/
def fRelAxioms : Finset addIdempSemiring.FinEquation :=
  flat16Axioms ∪ pathBaseFAxioms ∪ {pathMAxiom} ∪ pathEAxioms ∪ pathVAxioms ∪
    pathPAxioms ∪ {pathZAxiom}
/-- Finite equational basis of the ambient variety `F`. -/
def fBasis : Finset addIdempSemiring.FinEquation := aiAxioms ∪ fRelAxioms
/-- The ambient variety `F` of Section 6.3. -/
def varietyF : Set (Bundled.{0} addIdempSemiring.Structure) :=
  modelsFinEquations.{0, 0, 0} (fBasis : Set addIdempSemiring.FinEquation)
/-- Single summand `x_i y x_{i+1}` of `Φ_N`. -/
def phiNTerm (N : ℕ) (i : Fin (N + 1)) : addIdempSemiring.Term (Fin (N + 4)) :=
  mul3Term (.var ⟨i.1, by omega⟩) (.var ⟨N + 2, by omega⟩) (.var ⟨i.1 + 1, by omega⟩)
/-- Bounded-path identity `Φ_N : ∑_{i=0}^N x_i y x_{i+1} ≈ k^3` defining `D_N` for `N ≥ 1`. -/
def phiNEq (N : ℕ) : addIdempSemiring.FinEquation :=
  ⟨N + 4, termListSum ((List.finRange (N + 1)).map (phiNTerm N)) (by simp),
    powSuccTerm (.var ⟨N + 3, by omega⟩) 2⟩
/-- Finite equational basis of `D_N`. -/
def dNBasis (N : ℕ) : Finset addIdempSemiring.FinEquation := insert (phiNEq N) fBasis
/-- The bounded-path subvariety `D_N ⊆ F` (`N ≥ 1`). -/
def varietyDN (N : ℕ) : Set (Bundled.{0} addIdempSemiring.Structure) :=
  modelsFinEquations.{0, 0, 0} (dNBasis N : Set addIdempSemiring.FinEquation)
theorem varietyF_def :
    varietyF = modelsFinEquations.{0, 0, 0} (fBasis : Set addIdempSemiring.FinEquation) := rfl
theorem varietyDN_def (N : ℕ) :
    varietyDN N = modelsFinEquations.{0, 0, 0} (dNBasis N : Set _) := rfl
theorem pathBaseFAxioms_def : pathBaseFAxioms =
    { ⟨2, powSuccTerm (.var 0) 2, powSuccTerm (.var 1) 2⟩,
      ⟨1, addTerm (.var 0) (powSuccTerm (.var 0) 2), powSuccTerm (.var 0) 2⟩,
      ⟨1, powSuccTerm (.var 0) 1, powSuccTerm (.var 0) 2⟩,
      ⟨1, powSuccTerm (.var 0) 3, powSuccTerm (.var 0) 2⟩,
      ⟨4, mulTerm (mul3Term (.var 0) (.var 1) (.var 2)) (.var 3), powSuccTerm (.var 0) 2⟩ } := rfl
theorem pathEAxioms_def : pathEAxioms =
    { ⟨5, addTerm (mul3Term (.var 0) (.var 1) (.var 2)) (mulTerm (.var 1) (.var 3)),
        powSuccTerm (.var 4) 2⟩,
      ⟨5, addTerm (mul3Term (.var 0) (.var 1) (.var 2)) (mulTerm (.var 3) (.var 1)),
        powSuccTerm (.var 4) 2⟩ } := rfl
theorem pathVEq_def (leftA leftB : Bool) : pathVEq leftA leftB =
    ⟨6, addTerm (addTerm (if leftA then mul3Term (.var 0) (.var 1) (.var 2)
        else mul3Term (.var 2) (.var 1) (.var 0))
      (if leftB then mul3Term (.var 3) (.var 1) (.var 4)
        else mul3Term (.var 4) (.var 1) (.var 3)))
      (mulTerm (.var 0) (.var 3)), powSuccTerm (.var 5) 2⟩ := rfl
theorem pathPEq_def (leftA fwd : Bool) : pathPEq leftA fwd =
    ⟨6, addTerm (addTerm (if leftA then mul3Term (.var 0) (.var 1) (.var 2)
        else mul3Term (.var 2) (.var 1) (.var 0))
      (if fwd then mulTerm (.var 0) (.var 3) else mulTerm (.var 4) (.var 3)))
      (if fwd then mulTerm (.var 3) (.var 4) else mulTerm (.var 3) (.var 0)),
      powSuccTerm (.var 5) 2⟩ := rfl
theorem pathZAxiom_def : pathZAxiom =
    ⟨5, addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 2)))
      (mulTerm (.var 2) (.var 3)), powSuccTerm (.var 4) 2⟩ := rfl
theorem fRelAxioms_def : fRelAxioms =
    flat16Axioms ∪ pathBaseFAxioms ∪ {pathMAxiom} ∪ pathEAxioms ∪ pathVAxioms ∪
      pathPAxioms ∪ {pathZAxiom} := rfl
theorem isFinitelyBasedClass_varietyF : IsFinitelyBasedClass varietyF :=
  isFinitelyBasedClass_modelsFinEquations_of_finite fBasis.finite_toSet
theorem isFinitelyBasedClass_varietyDN (N : ℕ) : IsFinitelyBasedClass (varietyDN N) :=
  isFinitelyBasedClass_modelsFinEquations_of_finite (dNBasis N).finite_toSet
theorem varietyDN_subset_varietyF (N : ℕ) : varietyDN N ⊆ varietyF :=
  modelsFinEquations_anti (Finset.coe_subset.mpr (Finset.subset_insert _ _))
theorem varietyF_subset_aiSemiringClass : varietyF ⊆ aiSemiringClass.{0} :=
  modelsFinEquations_anti (Finset.coe_subset.mpr Finset.subset_union_left)
theorem satisfies_fRelAxioms_of_mem_varietyF {A : Bundled.{0} addIdempSemiring.Structure}
    (hA : A ∈ varietyF) : ∀ e ∈ fRelAxioms, SatisfiesEquation A e.2.1 e.2.2 := fun e he ↦
  mem_modelsFinEquations_iff.mp hA e (Finset.mem_coe.mpr (Finset.mem_union_right _ he))
theorem satisfies_phiNEq_of_mem_varietyDN {N : ℕ} {A : Bundled.{0} addIdempSemiring.Structure}
    (hA : A ∈ varietyDN N) : SatisfiesEquation A (phiNEq N).2.1 (phiNEq N).2.2 :=
  mem_modelsFinEquations_iff.mp hA (phiNEq N) (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))

/-- Unpacked semantic laws of `pathBaseFAxioms` in any compatible `AddIdempSemiring`. -/
theorem baseF_laws_of_sat {S : Type*} [AddIdempSemiring S] [addIdempSemiring.Structure S]
    [CompatibleAddIdempSemiring S] (hB : ∀ e ∈ pathBaseFAxioms, SatisfiesEquation S e.2.1 e.2.2) :
    (∀ x y : S, x * x * x = y * y * y) ∧ (∀ x : S, x + x * x * x = x * x * x) ∧
      (∀ x : S, x * x = x * x * x) ∧ (∀ x : S, x * x * x * x = x * x * x) ∧
      (∀ x y z t : S, x * y * z * t = x * x * x) := by
  have sat {n} (l r : addIdempSemiring.Term (Fin n))
      (h : (⟨n, l, r⟩ : addIdempSemiring.FinEquation) ∈ pathBaseFAxioms) := hB _ h
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x y z t ↦ ?_⟩
  · simpa using sat (n := 2) (powSuccTerm (.var 0) 2) (powSuccTerm (.var 1) 2)
      (by simp [pathBaseFAxioms]) ![x, y]
  · simpa using sat (n := 1) (addTerm (.var 0) (powSuccTerm (.var 0) 2))
      (powSuccTerm (.var 0) 2) (by simp [pathBaseFAxioms]) ![x]
  · simpa using sat (n := 1) (powSuccTerm (.var 0) 1) (powSuccTerm (.var 0) 2)
      (by simp [pathBaseFAxioms]) ![x]
  · simpa using sat (n := 1) (powSuccTerm (.var 0) 3) (powSuccTerm (.var 0) 2)
      (by simp [pathBaseFAxioms]) ![x]
  · simpa using sat (n := 4) (mulTerm (mul3Term (.var 0) (.var 1) (.var 2)) (.var 3))
      (powSuccTerm (.var 0) 2) (by simp [pathBaseFAxioms]) ![x, y, z, t]
private lemma baseF_kappa_isAbsorbingTop {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    (hB : ∀ e ∈ pathBaseFAxioms, SatisfiesEquation S e.2.1 e.2.2) (x₀ : S) :
    IsAbsorbingTop (x₀ * x₀ * x₀) := by
  obtain ⟨hcub, habs, _, hfour, _⟩ := baseF_laws_of_sat hB
  exact ⟨fun x ↦ by rw [← hcub x x₀, habs x], fun x ↦ by rw [add_comm, ← hcub x x₀, habs x],
    fun x ↦ by rw [← hcub x x₀, ← mul_assoc, ← mul_assoc, hfour x],
    fun x ↦ by rw [← hcub x x₀, hfour x]⟩
private lemma baseF_lift_four_le {S α : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    (hB : ∀ e ∈ pathBaseFAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (x₀ : S) (v : α → S) {w : FreeSemigroup α} (hw : 4 ≤ w.length) :
    FreeSemigroup.lift v w = x₀ * x₀ * x₀ := by
  obtain ⟨hcub, _, _, _, hquad⟩ := baseF_laws_of_sat hB
  have htop := baseF_kappa_isAbsorbingTop hB x₀
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp [FreeSemigroup.length_of] at hw
  | ih2 a₁ u₁ _ => induction u₁ using FreeSemigroup.recOnMul with
    | ih1 _ => simp [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hw
    | ih2 a₂ u₂ _ => induction u₂ using FreeSemigroup.recOnMul with
      | ih1 _ => simp [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hw
      | ih2 a₃ u₃ _ => induction u₃ using FreeSemigroup.recOnMul with
        | ih1 a₄ => simp only [map_mul, FreeSemigroup.lift_of, ← mul_assoc, hquad, hcub _ x₀]
        | ih2 a₄ u₄ _ =>
          simp only [map_mul, FreeSemigroup.lift_of, ← mul_assoc]
          rw [hquad (v a₁) (v a₂) (v a₃) (v a₄), hcub (v a₁) x₀, htop.top_mul]
private def shortWordCode (k : ℕ) (w : {w : FreeSemigroup (Fin k) // w.length ≤ 3}) :
    Fin k ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k × Fin k) := match w.1.tail with
  | [] => Sum.inl w.1.head | [b] => Sum.inr (Sum.inl (w.1.head, b))
  | [b, c] => Sum.inr (Sum.inr (w.1.head, b, c)) | _ => Sum.inl w.1.head
private lemma shortWordCode_injective (k : ℕ) : Function.Injective (shortWordCode k) := by
  rintro ⟨⟨h₁, t₁⟩, hw₁⟩ ⟨⟨h₂, t₂⟩, hw₂⟩ heq
  have hl {h : Fin k} {t : List (Fin k)}
      (ht : ({ head := h, tail := t } : FreeSemigroup (Fin k)).length ≤ 3) : t.length ≤ 2 := by
    have : ({ head := h, tail := t } : FreeSemigroup (Fin k)).length = t.length + 1 := by
      rw [← FreeSemigroup.length_toList, FreeSemigroup.toList_def, List.length_cons]
    omega
  have ht₁ := hl hw₁; have ht₂ := hl hw₂
  rcases t₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases t₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    simp only [shortWordCode, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at heq <;>
    try (simp only [List.length_cons] at ht₁ ht₂; omega)
  · subst heq; rfl
  · rcases heq with ⟨rfl, rfl⟩; rfl
  · rcases heq with ⟨rfl, rfl, rfl⟩; rfl
private lemma closure_finset_varietyF_finite_and_card (A : Bundled.{0} addIdempSemiring.Structure)
    (hA : A ∈ varietyF) (s : Finset A) :
    (Substructure.closure addIdempSemiring (s : Set A) : Set A).Finite ∧
      Nat.card (Substructure.closure addIdempSemiring (s : Set A)) ≤
        2 ^ (s.card + s.card ^ 2 + s.card ^ 3) + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · have hcl : (Substructure.closure addIdempSemiring (∅ : Set A) : Set A) = ∅ :=
      Set.Subset.antisymm (Substructure.closure_le (S := ⟨∅, fun {_} f _ hx ↦ by
        cases f <;> exact (hx 0).elim⟩) |>.mpr (Set.empty_subset _)) (Set.empty_subset _)
    have : IsEmpty (Substructure.closure addIdempSemiring (∅ : Set A)) :=
      ⟨fun ⟨_, hx⟩ ↦ by rw [← SetLike.mem_coe, hcl] at hx; exact hx⟩
    rw [Finset.coe_empty, hcl, Nat.card_of_isEmpty]; exact ⟨Set.finite_empty, Nat.zero_le _⟩
  let instA : AddIdempSemiring A := ofMemAiSemiringClass (varietyF_subset_aiSemiringClass hA)
  let _ : AddIdempSemiring A := instA
  have hcomp : @CompatibleAddIdempSemiring A instA.toAdd instA.toMul A.str :=
    (toStructure_ofMemAiSemiringClass (varietyF_subset_aiSemiringClass hA)) ▸
      @instCompatibleToStructure A instA
  have hB : ∀ e ∈ pathBaseFAxioms, SatisfiesEquation A e.2.1 e.2.2 :=
    fun e he ↦ satisfies_fRelAxioms_of_mem_varietyF hA e (by simp [fRelAxioms, he])
  let k := s.card; let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f : Fin k → A := fun i ↦ (e i).1
  have hrange : Set.range f = (s : Set A) := Set.ext fun x ↦
    ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [f]⟩⟩
  let x₀ : A := f ⟨0, Finset.card_pos.mpr hs_ne⟩; have htop := baseF_kappa_isAbsorbingTop hB x₀
  let W := {w : FreeSemigroup (Fin k) // w.length ≤ 3}
  have _ : Finite W := Finite.of_injective _ (shortWordCode_injective k)
  let _ := Fintype.ofFinite W
  let decode : Option (Finset W) → A
    | none => x₀ * x₀ * x₀
    | some T => if hT : T.Nonempty then finsetSum T hT (fun w ↦ FreeSemigroup.lift f w.1)
      else x₀ * x₀ * x₀
  have hsub : (Substructure.closure addIdempSemiring (s : Set A) : Set A) ⊆ Set.range decode := by
    intro x hx; rw [← hrange] at hx
    obtain ⟨t, rfl⟩ := (Substructure.mem_closure_range_iff_exists_term_realize f).mp hx
    rw [@realize_eq_finsetSum_wordSupport A (Fin k) instA A.str hcomp _ t f]
    by_cases h4 : ∃ w ∈ t.wordSupport, 4 ≤ w.length
    · obtain ⟨w, hw_mem, hw4⟩ := h4
      exact ⟨none, natLE_antisymm (by
        dsimp only [decode]; rw [← baseF_lift_four_le hB x₀ f hw4]
        exact natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift f) hw_mem)
        (natLE_iff.mpr (htop.add_top _))⟩
    push Not at h4; let T : Finset W := Finset.univ.filter fun w : W ↦ w.1 ∈ t.wordSupport
    have hT_ne : T.Nonempty := let ⟨w, hw⟩ := t.wordSupport_nonempty
      ⟨⟨w, Nat.lt_succ_iff.mp (h4 w hw)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    refine ⟨some T, ?_⟩; dsimp only [decode]; split_ifs
    exact natLE_antisymm ((finsetSum_natLE_iff _ _).mpr fun w hw ↦
        natLE_finsetSum t.wordSupport_nonempty _ (Finset.mem_filter.mp hw).2)
      ((finsetSum_natLE_iff _ _).mpr fun w hw ↦ natLE_finsetSum hT_ne
        (fun z ↦ FreeSemigroup.lift f z.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ
          ⟨w, Nat.lt_succ_iff.mp (h4 w hw)⟩, hw⟩))
  have hfin := Set.finite_range decode
  have hW_card : Fintype.card W ≤ k + k ^ 2 + k ^ 3 :=
    (Fintype.card_le_of_injective _ (shortWordCode_injective k)).trans_eq
      (by simp [Fintype.card_sum, Fintype.card_prod]; ring)
  refine ⟨hfin.subset hsub, (Nat.card_mono hfin hsub).trans ((Nat.card_le_card_of_surjective _
    (fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩ : Function.Surjective fun x : Option (Finset W) ↦
      (⟨decode x, ⟨x, rfl⟩⟩ : Set.range decode))).trans ?_)⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_finset]
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hW_card) 1
/-- Ambient variety `F` is locally finite. -/
theorem isLocallyFiniteClass_varietyF : IsLocallyFiniteClass varietyF :=
  fun _ hA _ hs ↦
    let _ := Classical.propDecidable
    hs.coe_toFinset ▸ (closure_finset_varietyF_finite_and_card _ hA hs.toFinset).1
/-- Every bounded-path subvariety `D_N` is locally finite. -/
theorem isLocallyFiniteClass_varietyDN (N : ℕ) : IsLocallyFiniteClass (varietyDN N) :=
  isLocallyFiniteClass_varietyF.mono (varietyDN_subset_varietyF N)
/-- Explicit cardinality bound: every substructure of `A ∈ F` generated by at most `r` elements
has at most `2^(r + r^2 + r^3) + 1` elements. -/
theorem natCard_closure_le_of_mem_varietyF {A : Bundled.{0} addIdempSemiring.Structure}
    (hA : A ∈ varietyF) {r : ℕ} {s : Finset A} (hs : s.card ≤ r) :
    Nat.card (Substructure.closure addIdempSemiring (s : Set A)) ≤
      2 ^ (r + r ^ 2 + r ^ 3) + 1 := by
  refine (closure_finset_varietyF_finite_and_card A hA s).2.trans ?_
  have := Nat.pow_le_pow_left hs 2; have := Nat.pow_le_pow_left hs 3
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)) 1
/-- Every `r`-generated member of `F` is finite and has at most `2^(r + r^2 + r^3) + 1`
elements. -/
theorem natCard_le_of_isGeneratedByCardLe_varietyF
    {A : Bundled.{0} addIdempSemiring.Structure} (hA : A ∈ varietyF) {r : ℕ}
    (hgen : IsGeneratedByCardLe addIdempSemiring A r) :
    Finite A ∧ Nat.card A ≤ 2 ^ (r + r ^ 2 + r ^ 3) + 1 := by
  rcases hgen with ⟨s, hsr, htop⟩
  refine ⟨isLocallyFiniteClass_varietyF.finite_of_isFinitelyGenerated hA
    ⟨(s : Set A), s.finite_toSet, htop⟩, ?_⟩
  have heq : Nat.card A = Nat.card (Substructure.closure addIdempSemiring (s : Set A)) :=
    Nat.card_congr ⟨fun x ↦ ⟨x, by rw [htop]; trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact heq.symm ▸ natCard_closure_le_of_mem_varietyF hA hsr
/-- Every `r`-generated member of `D_N` is finite and has at most `2^(r + r^2 + r^3) + 1`
elements. -/
theorem natCard_le_of_isGeneratedByCardLe_varietyDN {N : ℕ}
    {A : Bundled.{0} addIdempSemiring.Structure} (hA : A ∈ varietyDN N) {r : ℕ}
    (hgen : IsGeneratedByCardLe addIdempSemiring A r) :
    Finite A ∧ Nat.card A ≤ 2 ^ (r + r ^ 2 + r ^ 3) + 1 :=
  natCard_le_of_isGeneratedByCardLe_varietyF (varietyDN_subset_varietyF N hA) hgen
end VarietiesFAndDN

/-! ### Component Decomposition (`lem:path-components`) -/

section PathComponentsDecomposition

/-- Extract `IsFlatSemiring` witness for a subdirectly irreducible `S` satisfying `fRelAxioms`. -/
theorem isFlatSemiring_of_fRel {S : Type u} [AddIdempSemiring S]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S) : IsFlatSemiring S :=
  isFlatSemiring_of_subdirectlyIrreducible_flat16 hsi fun e he ↦ hF e (by simp [fRelAxioms, he])
/-- Distinguished absorbing zero/top element `∞`. -/
noncomputable def pathInfty (S : Type u) [AddIdempSemiring S]
    (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
    (hsi : IsSubdirectlyIrreducible addIdempSemiring S) : S :=
  @flatZero S _ (isFlatSemiring_of_fRel hF hsi)

section InftyAndTerminal

variable {S : Type u} [AddIdempSemiring S]
  (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
  (hsi : IsSubdirectlyIrreducible addIdempSemiring S)

theorem pathInfty_mul (x : S) : pathInfty S hF hsi * x = pathInfty S hF hsi :=
  let _ := isFlatSemiring_of_fRel hF hsi; flatZero_mul x
theorem mul_pathInfty (x : S) : x * pathInfty S hF hsi = pathInfty S hF hsi :=
  let _ := isFlatSemiring_of_fRel hF hsi; mul_flatZero x
theorem pathInfty_add (x : S) : pathInfty S hF hsi + x = pathInfty S hF hsi :=
  let _ := isFlatSemiring_of_fRel hF hsi; flatZero_add x
theorem add_pathInfty (x : S) : x + pathInfty S hF hsi = pathInfty S hF hsi :=
  let _ := isFlatSemiring_of_fRel hF hsi; add_flatZero x
theorem add_eq_pathInfty_of_ne {a b : S} (hab : a ≠ b) : a + b = pathInfty S hF hsi :=
  let _ := isFlatSemiring_of_fRel hF hsi; add_eq_flatZero_of_ne hab
theorem eq_of_add_ne_pathInfty {a b : S} (h : a + b ≠ pathInfty S hF hsi) : a = b :=
  let _ := isFlatSemiring_of_fRel hF hsi; eq_of_add_ne_flatZero h
theorem mul_left_cancel_of_ne_pathInfty {a b c : S} (heq : a * b = a * c)
    (hne : a * b ≠ pathInfty S hF hsi) : b = c :=
  let _ := isFlatSemiring_of_fRel hF hsi; mul_left_cancel_of_ne_flatZero heq hne
theorem mul_right_cancel_of_ne_pathInfty {a b c : S} (heq : a * b = c * b)
    (hne : a * b ≠ pathInfty S hF hsi) : a = c :=
  let _ := isFlatSemiring_of_fRel hF hsi; mul_right_cancel_of_ne_flatZero heq hne
include hF in
private lemma baseF_sat : ∀ e ∈ pathBaseFAxioms, SatisfiesEquation S e.2.1 e.2.2 :=
  fun e he ↦ hF e (by simp [fRelAxioms, he])
theorem cube_eq_pathInfty (x : S) : x * x * x = pathInfty S hF hsi := by
  let _ := isFlatSemiring_of_fRel hF hsi; have _ := hsi.nontrivial
  obtain ⟨hcub, habs, _, _, _⟩ := baseF_laws_of_sat (baseF_sat hF)
  obtain ⟨y, hy⟩ := exists_ne (x * x * x)
  rw [← hcub y x, ← habs y]; exact add_eq_pathInfty_of_ne hF hsi fun h ↦ hy (h.trans (hcub y x))
theorem sq_eq_pathInfty (x : S) : x * x = pathInfty S hF hsi :=
  ((baseF_laws_of_sat (baseF_sat hF)).2.2.1 x).trans (cube_eq_pathInfty hF hsi x)
theorem four_mul_eq_pathInfty (x y z t : S) : x * y * z * t = pathInfty S hF hsi :=
  ((baseF_laws_of_sat (baseF_sat hF)).2.2.2.2 x y z t).trans (cube_eq_pathInfty hF hsi x)
include hF in
private lemma pathM_sat (a b c a' b' c' : S) :
    a * b * c + a' * b' * c' = a * b * c + a' * b' * c' + a * b' * c := by
  simpa [pathMAxiom] using hF pathMAxiom (by simp [fRelAxioms]) ![a, b, c, a', b', c']
private lemma pathE_sat (x y z t : S) :
    x * y * z + y * t = pathInfty S hF hsi ∧ x * y * z + t * y = pathInfty S hF hsi :=
  ⟨by simpa [cube_eq_pathInfty hF hsi x] using
      hF ⟨5, addTerm (mul3Term (.var 0) (.var 1) (.var 2)) (mulTerm (.var 1) (.var 3)),
        powSuccTerm (.var 4) 2⟩ (by simp [fRelAxioms, pathEAxioms]) ![x, y, z, t, x],
   by simpa [cube_eq_pathInfty hF hsi x] using
      hF ⟨5, addTerm (mul3Term (.var 0) (.var 1) (.var 2)) (mulTerm (.var 3) (.var 1)),
        powSuccTerm (.var 4) 2⟩ (by simp [fRelAxioms, pathEAxioms]) ![x, y, z, t, x]⟩
private lemma pathV_sat (leftA leftB : Bool) (a y r b s : S) :
    (if leftA then a * y * r else r * y * a) +
      (if leftB then b * y * s else s * y * b) + a * b = pathInfty S hF hsi := by
  have he := hF (pathVEq leftA leftB) (by simp [fRelAxioms, pathVAxioms,
    Finset.mem_image.mpr ⟨(leftA, leftB), Finset.mem_univ _, rfl⟩]) ![a, y, r, b, s, a]
  cases leftA <;> cases leftB <;> simpa [pathVEq, cube_eq_pathInfty hF hsi a] using he
private lemma pathP_sat (leftA fwd : Bool) (a y r b d : S) :
    (if leftA then a * y * r else r * y * a) + (if fwd then a * b else d * b) +
      (if fwd then b * d else b * a) = pathInfty S hF hsi := by
  have he := hF (pathPEq leftA fwd) (by simp [fRelAxioms, pathPAxioms,
    Finset.mem_image.mpr ⟨(leftA, fwd), Finset.mem_univ _, rfl⟩]) ![a, y, r, b, d, a]
  cases leftA <;> cases fwd <;> simpa [pathPEq, cube_eq_pathInfty hF hsi a] using he
private lemma pathZ_sat (x y z t : S) : x * y + y * z + z * t = pathInfty S hF hsi := by
  simpa [pathZAxiom, cube_eq_pathInfty hF hsi x] using
    hF pathZAxiom (by simp [fRelAxioms]) ![x, y, z, t, x]
/-- Predicate for a non-`∞` element `w` to be multiplicatively terminal (`w S = S w = {∞}`). -/
def IsTerminalElement (w : S) : Prop :=
  w ≠ pathInfty S hF hsi ∧ ∀ x : S, w * x = pathInfty S hF hsi ∧ x * w = pathInfty S hF hsi
theorem isTerminalElement_def (w : S) : IsTerminalElement hF hsi w =
    (w ≠ pathInfty S hF hsi ∧ ∀ x : S, w * x = pathInfty S hF hsi ∧ x * w = pathInfty S hF hsi) :=
  rfl
/-- Step 1 of `lem:path-components`: there is a unique terminal element `ω ≠ ∞`. -/
theorem existsUnique_terminal : ∃! ω : S, IsTerminalElement hF hsi ω := by
  classical
  let _ := isFlatSemiring_of_fRel hF hsi; have _ := hsi.nontrivial
  let inf := pathInfty S hF hsi
  have hfour (x y z t : S) : x * y * z * t = inf ∧ t * (x * y * z) = inf :=
    ⟨four_mul_eq_pathInfty hF hsi x y z t,
      by rw [← mul_assoc, ← mul_assoc]; exact four_mul_eq_pathInfty hF hsi t x y z⟩
  have hex : ∃ ω : S, IsTerminalElement hF hsi ω := by
    obtain ⟨s, hs⟩ := exists_ne inf
    by_cases hst : ∀ x : S, s * x = inf ∧ x * s = inf; · exact ⟨s, hs, hst⟩
    push Not at hst; obtain ⟨x, hx⟩ := hst
    obtain ⟨a, b, hab⟩ : ∃ a b : S, a * b ≠ inf :=
      if h : s * x = inf then ⟨x, s, hx h⟩ else ⟨s, x, h⟩
    by_cases hdt : ∀ y : S, a * b * y = inf ∧ y * (a * b) = inf; · exact ⟨a * b, hab, hdt⟩
    push Not at hdt; obtain ⟨y, hy⟩ := hdt
    exact if hy1 : a * b * y = inf then ⟨y * a * b, by rw [mul_assoc]; exact hy hy1, hfour y a b⟩
      else ⟨a * b * y, hy1, hfour a b y⟩
  obtain ⟨ω, hω⟩ := hex; refine ⟨ω, hω, fun w hw ↦ by_contra fun hne ↦ ?_⟩
  have hIdeal (u : S) (hu : IsTerminalElement hF hsi u) : IsIdealFilter ({inf, u} : Set S) :=
    isIdealFilter_of_mulIdeal (J := {inf, u}) (Set.mem_insert _ _)
      (fun a _ hb ↦ .inl (hb.elim (fun h ↦ by rw [h]; exact mul_pathInfty hF hsi a)
        (· ▸ (hu.2 a).2)))
      (fun _ ha b ↦ .inl (ha.elim (fun h ↦ by rw [h]; exact pathInfty_mul hF hsi b)
        (· ▸ (hu.2 b).1)))
  let c₁ := idealCongruence (hIdeal ω hω); let c₂ := idealCongruence (hIdeal w hw)
  have hc_ne (u : S) (hu : IsTerminalElement hF hsi u) : idealCongruence (hIdeal u hu) ≠ ⊥ :=
    fun hb ↦ hu.1 <| by
      have h : idealCongruence (hIdeal u hu) inf u := .inr ⟨.inl rfl, .inr rfl⟩
      rw [hb, Congruence.bot_rel] at h; exact h.symm
  have hinf : sInf ({c₁, c₂} : Set (addIdempSemiring.Congruence S)) = ⊥ := by
    rw [sInf_pair]; ext x y; rw [Congruence.inf_rel, Congruence.bot_rel]
    refine ⟨fun ⟨h1, h2⟩ ↦ by_contra fun hxy ↦ ?_, fun h ↦ h ▸ ⟨c₁.refl x, c₂.refl x⟩⟩
    rcases h1 with rfl | ⟨hx1, hy1⟩; · exact hxy rfl
    rcases h2 with rfl | ⟨hx2, hy2⟩; · exact hxy rfl
    have hpt : ∀ z ∈ ({inf, ω} : Set S), z ∈ ({inf, w} : Set S) → z = inf := by
      rintro z (rfl | rfl) (hz | hz); exacts [rfl, rfl, hz, (hne hz.symm).elim]
    exact hxy ((hpt x hx1 hx2).trans (hpt y hy1 hy2).symm)
  rcases (_root_.isCompletelyMeetIrred_iff.mp (isSubdirectlyIrreducible_iff.mp hsi))
      {c₁, c₂} hinf with h1 | h2 <;> [exact hc_ne ω hω h1.symm; exact hc_ne w hw h2.symm]
end InftyAndTerminal

section PathObjects
variable (S : Type u) [AddIdempSemiring S]
  (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
  (hsi : IsSubdirectlyIrreducible addIdempSemiring S)
/-- The unique terminal element `ω ≠ ∞` of `S`. -/
noncomputable def pathOmega : S := Classical.choose (existsUnique_terminal hF hsi).exists
/-- The unique common middle factor `e` of all nonabsorbing triples (when one exists). -/
noncomputable def pathMiddle (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) : S :=
  htri.choose_spec.choose
/-- Set `A` of endpoints of nonabsorbing triples. -/
def pathA : Set S :=
  {a : S | ∃ b c : S, a * b * c ≠ pathInfty S hF hsi ∨ b * c * a ≠ pathInfty S hF hsi}
/-- Set `B = {p_a = a * e | a → b for some b}`. -/
def pathB : Set S := {p : S | ∃ a b e : S, a * e * b = pathOmega S hF hsi ∧ p = a * e}
/-- Set `C = {q_b = e * b | a → b for some a}`. -/
def pathC : Set S := {q : S | ∃ a b e : S, a * e * b = pathOmega S hF hsi ∧ q = e * b}
/-- Residual set `R = S \ ({∞, ω, e} ∪ A ∪ B ∪ C)` (equals `S \ {∞, ω}` if no triple exists). -/
def pathR : Set S :=
  {x : S | x ≠ pathInfty S hF hsi ∧ x ≠ pathOmega S hF hsi ∧
    (∀ a b c : S, a * b * c = pathInfty S hF hsi ∨ x ≠ b) ∧
    x ∉ pathA S hF hsi ∧ x ∉ pathB S hF hsi ∧ x ∉ pathC S hF hsi}
/-- Directed edge `a → b` on `A`: `a * e * b = ω`. -/
def pathEdge (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (a b : S) : Prop :=
  a * pathMiddle S hF hsi htri * b = pathOmega S hF hsi
/-- Residual binary edge `x ⇝ y`: `x * y = ω`. -/
def resEdge (x y : S) : Prop := x * y = pathOmega S hF hsi
/-- Predicate identifying the non-leaf elements of `R` (those not `⇝`-adjacent to `A`). -/
def IsNonLeafPathR (r : S) : Prop :=
  r ∈ pathR S hF hsi ∧ ∀ a ∈ pathA S hF hsi, ¬ resEdge S hF hsi r a ∧ ¬ resEdge S hF hsi a r
/-- Single component-link step on `S \ {∞, ω, e}` uniting `A`-components with their `B`, `C`,
and attached `R`-leaves while keeping remaining `R`-paths separate. -/
def CompStep (x y : S) : Prop :=
  (∃ htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi, pathEdge S hF hsi htri x y) ∨
  (∃ (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (b : S),
    pathEdge S hF hsi htri y b ∧ x = y * pathMiddle S hF hsi htri) ∨
  (∃ (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (a : S),
    pathEdge S hF hsi htri a y ∧ x = pathMiddle S hF hsi htri * y) ∨
  ((x ∈ pathR S hF hsi ∨ x ∈ pathA S hF hsi) ∧
    (y ∈ pathR S hF hsi ∨ y ∈ pathA S hF hsi) ∧ resEdge S hF hsi x y)
/-- Component equivalence relation on `S`. -/
def sameComponent (x y : S) : Prop := Relation.EqvGen (CompStep S hF hsi) x y
end PathObjects

section StructureAndTable
variable {S : Type u} [AddIdempSemiring S]
  (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
  (hsi : IsSubdirectlyIrreducible addIdempSemiring S)
theorem pathEdge_def (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (a b : S) :
    pathEdge S hF hsi htri a b = (a * pathMiddle S hF hsi htri * b = pathOmega S hF hsi) := rfl
theorem pathOmega_spec : IsTerminalElement hF hsi (pathOmega S hF hsi) :=
  Classical.choose_spec (existsUnique_terminal hF hsi).exists
theorem pathOmega_ne_pathInfty : pathOmega S hF hsi ≠ pathInfty S hF hsi :=
  (pathOmega_spec hF hsi).1
theorem pathOmega_mul (x : S) : pathOmega S hF hsi * x = pathInfty S hF hsi :=
  ((pathOmega_spec hF hsi).2 x).1
theorem mul_pathOmega (x : S) : x * pathOmega S hF hsi = pathInfty S hF hsi :=
  ((pathOmega_spec hF hsi).2 x).2
theorem eq_pathOmega_of_isTerminal {w : S} (hw : IsTerminalElement hF hsi w) :
    w = pathOmega S hF hsi :=
  (existsUnique_terminal hF hsi).unique hw (pathOmega_spec hF hsi)
theorem triple_mul_eq_pathOmega_of_ne_infty {a b c : S}
    (h : a * b * c ≠ pathInfty S hF hsi) : a * b * c = pathOmega S hF hsi :=
  eq_pathOmega_of_isTerminal hF hsi ⟨h, fun z ↦ ⟨four_mul_eq_pathInfty hF hsi a b c z,
    by rw [← mul_assoc, ← mul_assoc]; exact four_mul_eq_pathInfty hF hsi z a b c⟩⟩
theorem exists_ne_infty_mul_of_ne {x : S} (hx1 : x ≠ pathInfty S hF hsi)
    (hx2 : x ≠ pathOmega S hF hsi) :
    ∃ y : S, x * y ≠ pathInfty S hF hsi ∨ y * x ≠ pathInfty S hF hsi := by
  by_contra hno; push Not at hno; exact hx2 (eq_pathOmega_of_isTerminal hF hsi ⟨hx1, hno⟩)
/-- Step 2 of `lem:path-components`: any two nonabsorbing triples share the same middle factor. -/
theorem middle_eq_of_triple_ne_infty {a b c a' b' c' : S}
    (h1 : a * b * c ≠ pathInfty S hF hsi) (h2 : a' * b' * c' ≠ pathInfty S hF hsi) :
    b = b' := by
  let _ := isFlatSemiring_of_fRel hF hsi
  have h1w := triple_mul_eq_pathOmega_of_ne_infty hF hsi h1
  have hm := pathM_sat hF a b c a' b' c'
  rw [h1w, triple_mul_eq_pathOmega_of_ne_infty hF hsi h2, add_self, add_comm] at hm
  have hmid := eq_of_add_ne_pathInfty hF hsi (hm ▸ pathOmega_ne_pathInfty hF hsi)
  have hbc := mul_left_cancel_of_ne_pathInfty hF hsi
    (show a * (b * c) = a * (b' * c) by rw [← mul_assoc, ← mul_assoc, h1w, hmid])
    (by rw [← mul_assoc, h1w]; exact pathOmega_ne_pathInfty hF hsi)
  exact mul_right_cancel_of_ne_pathInfty hF hsi hbc fun hz ↦
    h1 (by rw [mul_assoc, hz, mul_pathInfty hF hsi])
theorem eq_pathMiddle_of_triple_ne_infty (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {a b c : S} (h : a * b * c ≠ pathInfty S hF hsi) : b = pathMiddle S hF hsi htri :=
  middle_eq_of_triple_ne_infty hF hsi h htri.choose_spec.choose_spec.choose_spec
theorem exists_triple_with_pathMiddle (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) :
    ∃ a c : S, a * pathMiddle S hF hsi htri * c = pathOmega S hF hsi :=
  ⟨htri.choose, htri.choose_spec.choose_spec.choose,
    triple_mul_eq_pathOmega_of_ne_infty hF hsi htri.choose_spec.choose_spec.choose_spec⟩
/-- Core algebraic properties of the common middle factor `e`: `e ≠ ∞`, `e ≠ ω`, `e^2 = ∞`,
`e` is not a binary product, and neither `e * t` nor `t * e` equals `ω`. -/
theorem pathMiddle_props (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) :
    pathMiddle S hF hsi htri ≠ pathInfty S hF hsi ∧
    pathMiddle S hF hsi htri ≠ pathOmega S hF hsi ∧
    pathMiddle S hF hsi htri * pathMiddle S hF hsi htri = pathInfty S hF hsi ∧
    (∀ x y : S, x * y ≠ pathMiddle S hF hsi htri) ∧
    (∀ t : S, pathMiddle S hF hsi htri * t ≠ pathOmega S hF hsi) ∧
    (∀ t : S, t * pathMiddle S hF hsi htri ≠ pathOmega S hF hsi) := by
  let _ := isFlatSemiring_of_fRel hF hsi
  obtain ⟨a, c, hac⟩ := exists_triple_with_pathMiddle hF hsi htri
  have hnw := pathOmega_ne_pathInfty hF hsi; let e := pathMiddle S hF hsi htri
  refine ⟨fun h0 ↦ hnw (by
      rw [h0, mul_pathInfty hF hsi, pathInfty_mul hF hsi] at hac; exact hac.symm),
    fun h0 ↦ hnw (by rw [h0, mul_pathOmega hF hsi, pathInfty_mul hF hsi] at hac; exact hac.symm),
    sq_eq_pathInfty hF hsi _, fun x y heq ↦ hnw (by
      rw [← heq, ← mul_assoc, four_mul_eq_pathInfty hF hsi a x y c] at hac; exact hac.symm),
    fun t ht ↦ hnw (by
      have h := (pathE_sat hF hsi a e c t).1; rw [hac, ht, add_self] at h; exact h),
    fun t ht ↦ hnw (by
      have h := (pathE_sat hF hsi a e c t).2; rw [hac, ht, add_self] at h; exact h)⟩
theorem pathEdge_mem_left {htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi} {a b : S}
    (h : pathEdge S hF hsi htri a b) : a ∈ pathA S hF hsi :=
  ⟨pathMiddle S hF hsi htri, b, .inl (h ▸ pathOmega_ne_pathInfty hF hsi)⟩
theorem pathEdge_mem_right {htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi} {a b : S}
    (h : pathEdge S hF hsi htri a b) : b ∈ pathA S hF hsi :=
  ⟨a, pathMiddle S hF hsi htri, .inr (h ▸ pathOmega_ne_pathInfty hF hsi)⟩
theorem mem_pathA_iff_exists_pathEdge
    (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) {a : S} :
    a ∈ pathA S hF hsi ↔
      (∃ b : S, pathEdge S hF hsi htri a b) ∨ (∃ b : S, pathEdge S hF hsi htri b a) := by
  refine ⟨?_, fun h ↦ h.elim (fun ⟨_, h⟩ ↦ pathEdge_mem_left hF hsi h)
      (fun ⟨_, h⟩ ↦ pathEdge_mem_right hF hsi h)⟩
  rintro ⟨b, c, hbc | hbc⟩
  · refine .inl ⟨c, ?_⟩; rw [pathEdge, ← eq_pathMiddle_of_triple_ne_infty hF hsi htri hbc]
    exact triple_mul_eq_pathOmega_of_ne_infty hF hsi hbc
  · refine .inr ⟨b, ?_⟩; rw [pathEdge, ← eq_pathMiddle_of_triple_ne_infty hF hsi htri hbc]
    exact triple_mul_eq_pathOmega_of_ne_infty hF hsi hbc
theorem mem_pathB_iff (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) {p : S} :
    p ∈ pathB S hF hsi ↔
      ∃ a : S, p = a * pathMiddle S hF hsi htri ∧ ∃ b : S, pathEdge S hF hsi htri a b :=
  ⟨fun ⟨a, b, _, hab, hp⟩ ↦ by
    obtain rfl := eq_pathMiddle_of_triple_ne_infty hF hsi htri
      (hab ▸ pathOmega_ne_pathInfty hF hsi)
    exact ⟨a, hp, b, hab⟩, fun ⟨a, hp, b, hab⟩ ↦ ⟨a, b, _, hab, hp⟩⟩
theorem mem_pathC_iff (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) {q : S} :
    q ∈ pathC S hF hsi ↔
      ∃ b : S, q = pathMiddle S hF hsi htri * b ∧ ∃ a : S, pathEdge S hF hsi htri a b :=
  ⟨fun ⟨a, b, _, hab, hq⟩ ↦ by
    obtain rfl := eq_pathMiddle_of_triple_ne_infty hF hsi htri
      (hab ▸ pathOmega_ne_pathInfty hF hsi)
    exact ⟨b, hq, a, hab⟩, fun ⟨b, hq, a, hab⟩ ↦ ⟨a, b, _, hab, hq⟩⟩
theorem mem_pathR_iff (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) {x : S} :
    x ∈ pathR S hF hsi ↔
      x ≠ pathInfty S hF hsi ∧ x ≠ pathOmega S hF hsi ∧ x ≠ pathMiddle S hF hsi htri ∧
        x ∉ pathA S hF hsi ∧ x ∉ pathB S hF hsi ∧ x ∉ pathC S hF hsi := by
  simp only [pathR, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ⟨fun h hx ↦ ?_, fun hx a b c ↦ ?_⟩ Iff.rfl
  · obtain ⟨a, c, hac⟩ := exists_triple_with_pathMiddle hF hsi htri
    exact (h a (pathMiddle S hF hsi htri) c).elim
      (fun h0 ↦ pathOmega_ne_pathInfty hF hsi (hac.symm.trans h0)) (· hx)
  · exact by_cases (fun (h0 : a * b * c = pathInfty S hF hsi) ↦ .inl h0)
      (fun h0 ↦ .inr fun hxb ↦ hx (hxb.trans (eq_pathMiddle_of_triple_ne_infty hF hsi htri h0)))
theorem pathSets_empty_of_not_triple (htri : ¬ ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) :
    pathA S hF hsi = ∅ ∧ pathB S hF hsi = ∅ ∧ pathC S hF hsi = ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [pathA, pathB, pathC,
    Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  · rintro ⟨b, c, h | h⟩ <;> exact htri ⟨_, _, _, h⟩
  · exact fun ⟨a, b, e, hab, _⟩ ↦ htri ⟨a, e, b, hab ▸ pathOmega_ne_pathInfty hF hsi⟩
  · exact fun ⟨a, b, e, hab, _⟩ ↦ htri ⟨a, e, b, hab ▸ pathOmega_ne_pathInfty hF hsi⟩
theorem mem_pathR_iff_of_not_triple (htri : ¬ ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {x : S} : x ∈ pathR S hF hsi ↔ x ≠ pathInfty S hF hsi ∧ x ≠ pathOmega S hF hsi := by
  obtain ⟨hA, hB, hC⟩ := pathSets_empty_of_not_triple hF hsi htri
  simp only [pathR, Set.mem_ofPred_eq, hA, hB, hC, Set.mem_empty_iff_false, not_false_eq_true,
    and_true]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun a b c ↦
    .inl (by_contra fun hne ↦ htri ⟨a, b, c, hne⟩)⟩⟩
/-- Any element of `A` cannot equal any binary product `x * y`. -/
theorem not_mem_pathA_of_eq_mul {x y a : S} (ha : a ∈ pathA S hF hsi) : x * y ≠ a := fun heq ↦ by
  rcases ha with ⟨b, c, h | h⟩ <;> apply h
  · rw [← heq, mul_assoc, ← mul_assoc]; exact four_mul_eq_pathInfty hF hsi x y b c
  · rw [← heq, ← mul_assoc]; exact four_mul_eq_pathInfty hF hsi b c x y
/-- Disjointness of all pieces of the partition `S = {∞, ω, e} ∪̇ A ∪̇ B ∪̇ C ∪̇ R`. -/
theorem pathPartition_disjoint :
    (pathInfty S hF hsi ∉ pathA S hF hsi ∧ pathInfty S hF hsi ∉ pathB S hF hsi ∧
      pathInfty S hF hsi ∉ pathC S hF hsi) ∧
    (pathOmega S hF hsi ∉ pathA S hF hsi ∧ pathOmega S hF hsi ∉ pathB S hF hsi ∧
      pathOmega S hF hsi ∉ pathC S hF hsi) ∧
    (∀ htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi,
      pathMiddle S hF hsi htri ∉ pathA S hF hsi ∧ pathMiddle S hF hsi htri ∉ pathB S hF hsi ∧
      pathMiddle S hF hsi htri ∉ pathC S hF hsi) ∧
    Disjoint (pathA S hF hsi) (pathB S hF hsi) ∧ Disjoint (pathA S hF hsi) (pathC S hF hsi) ∧
    Disjoint (pathB S hF hsi) (pathC S hF hsi) := by
  have hnw := pathOmega_ne_pathInfty hF hsi
  have hzero {u : S} (hu : ∀ x : S, u * x = pathInfty S hF hsi ∧ x * u = pathInfty S hF hsi) :
      u ∉ pathA S hF hsi ∧ u ∉ pathB S hF hsi ∧ u ∉ pathC S hF hsi :=
    ⟨by rintro ⟨b, c, h | h⟩; exacts [h (by rw [(hu b).1, pathInfty_mul hF hsi]), h (hu _).2],
     fun ⟨_, _, _, hab, heq⟩ ↦ hnw (by rw [← heq, (hu _).1] at hab; exact hab.symm),
     fun ⟨_, _, _, hab, heq⟩ ↦ hnw (by rw [mul_assoc, ← heq, (hu _).2] at hab; exact hab.symm)⟩
  refine ⟨hzero fun x ↦ ⟨pathInfty_mul hF hsi x, mul_pathInfty hF hsi x⟩,
    hzero fun x ↦ ⟨pathOmega_mul hF hsi x, mul_pathOmega hF hsi x⟩, fun htri ↦ ?_,
    Set.disjoint_left.mpr fun _ h ⟨_, _, _, _, e⟩ ↦ not_mem_pathA_of_eq_mul hF hsi h e.symm,
    Set.disjoint_left.mpr fun _ h ⟨_, _, _, _, e⟩ ↦ not_mem_pathA_of_eq_mul hF hsi h e.symm, ?_⟩
  · have hp := pathMiddle_props hF hsi htri
    refine ⟨fun h ↦ ?_,
      fun h ↦ by
        obtain ⟨_, heq, _⟩ := (mem_pathB_iff hF hsi htri).mp h
        exact hp.2.2.2.1 _ _ heq.symm,
      fun h ↦ by
        obtain ⟨_, heq, _⟩ := (mem_pathC_iff hF hsi htri).mp h
        exact hp.2.2.2.1 _ _ heq.symm⟩
    rcases (mem_pathA_iff_exists_pathEdge hF hsi htri).mp h with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      dsimp only [pathEdge] at hb
    · rw [hp.2.2.1, pathInfty_mul hF hsi] at hb; exact hnw hb.symm
    · rw [mul_assoc, hp.2.2.1, mul_pathInfty hF hsi] at hb; exact hnw hb.symm
  · rw [Set.disjoint_left]; rintro d ⟨a, b, e, hab, rfl⟩ ⟨a', b', e', hab', hd⟩
    have htri : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi := ⟨a, e, b, hab ▸ hnw⟩
    obtain rfl := eq_pathMiddle_of_triple_ne_infty hF hsi htri (hab ▸ hnw)
    obtain rfl := eq_pathMiddle_of_triple_ne_infty hF hsi htri (hab' ▸ hnw)
    have hb' := eq_pathMiddle_of_triple_ne_infty hF hsi htri (by rw [← hd, hab]; exact hnw)
    rw [hb', (pathMiddle_props hF hsi htri).2.2.1] at hd
    rw [hd, pathInfty_mul hF hsi] at hab; exact hnw hab.symm
theorem partition_of_triple (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (x : S) :
    x = pathInfty S hF hsi ∨ x = pathOmega S hF hsi ∨ x = pathMiddle S hF hsi htri ∨
      x ∈ pathA S hF hsi ∨ x ∈ pathB S hF hsi ∨ x ∈ pathC S hF hsi ∨ x ∈ pathR S hF hsi := by
  classical
  simp only [or_iff_not_imp_left]
  exact fun h1 h2 h3 h4 h5 h6 ↦ (mem_pathR_iff hF hsi htri).mpr ⟨h1, h2, h3, h4, h5, h6⟩
/-- Functionality of `(A, →)` and `eq:path-edge-equivalence`. -/
theorem pathEdge_right_unique (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {a b c : S} (hab : pathEdge S hF hsi htri a b) (hac : pathEdge S hF hsi htri a c) : b = c :=
  mul_left_cancel_of_ne_pathInfty hF hsi (hab.trans hac.symm)
    (hab ▸ pathOmega_ne_pathInfty hF hsi)
theorem pathEdge_left_unique (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {a b c : S} (hac : pathEdge S hF hsi htri a c) (hbc : pathEdge S hF hsi htri b c) : a = b := by
  rw [pathEdge, mul_assoc] at hac hbc
  exact mul_right_cancel_of_ne_pathInfty hF hsi (hac.trans hbc.symm)
    (hac ▸ pathOmega_ne_pathInfty hF hsi)
theorem pathEdge_equiv_mul (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (a b : S) :
    ((a * pathMiddle S hF hsi htri) * b = pathOmega S hF hsi ↔ pathEdge S hF hsi htri a b) ∧
      (a * (pathMiddle S hF hsi htri * b) = pathOmega S hF hsi ↔ pathEdge S hF hsi htri a b) :=
  ⟨Iff.rfl, by rw [← mul_assoc]; exact Iff.rfl⟩
theorem mul_pathMiddle_inj {htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi}
    {a a' : S} (heq : a * pathMiddle S hF hsi htri = a' * pathMiddle S hF hsi htri)
    (hne : a * pathMiddle S hF hsi htri ≠ pathInfty S hF hsi) : a = a' :=
  mul_right_cancel_of_ne_pathInfty hF hsi heq hne
theorem pathMiddle_mul_inj {htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi}
    {b b' : S} (heq : pathMiddle S hF hsi htri * b = pathMiddle S hF hsi htri * b')
    (hne : pathMiddle S hF hsi htri * b ≠ pathInfty S hF hsi) : b = b' :=
  mul_left_cancel_of_ne_pathInfty hF hsi heq hne
theorem mul_pathMiddle_ne_infty_iff (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (a : S) :
    a * pathMiddle S hF hsi htri ≠ pathInfty S hF hsi ↔ ∃ b : S, pathEdge S hF hsi htri a b := by
  refine ⟨fun hae ↦ ?_, fun ⟨b, hab⟩ h0 ↦ pathOmega_ne_pathInfty hF hsi
    (by dsimp only [pathEdge] at hab; rw [h0, pathInfty_mul hF hsi] at hab; exact hab.symm)⟩
  obtain ⟨b, hb | hb⟩ := exists_ne_infty_mul_of_ne hF hsi hae
    ((pathMiddle_props hF hsi htri).2.2.2.2.2 a)
  · exact ⟨b, triple_mul_eq_pathOmega_of_ne_infty hF hsi hb⟩
  · rw [← mul_assoc] at hb; have hmid := eq_pathMiddle_of_triple_ne_infty hF hsi htri hb
    rw [mul_assoc, hmid, (pathMiddle_props hF hsi htri).2.2.1, mul_pathInfty hF hsi] at hb
    exact (hb rfl).elim
theorem pathMiddle_mul_ne_infty_iff (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) (b : S) :
    pathMiddle S hF hsi htri * b ≠ pathInfty S hF hsi ↔ ∃ a : S, pathEdge S hF hsi htri a b := by
  refine ⟨fun heb ↦ ?_, fun ⟨a, hab⟩ h0 ↦ pathOmega_ne_pathInfty hF hsi (by
    dsimp only [pathEdge] at hab; rw [mul_assoc, h0, mul_pathInfty hF hsi] at hab; exact hab.symm)⟩
  obtain ⟨a, ha | ha⟩ := exists_ne_infty_mul_of_ne hF hsi heb
    ((pathMiddle_props hF hsi htri).2.2.2.2.1 b)
  · have hmid := eq_pathMiddle_of_triple_ne_infty hF hsi htri ha
    rw [hmid, (pathMiddle_props hF hsi htri).2.2.1, pathInfty_mul hF hsi] at ha
    exact (ha rfl).elim
  · rw [← mul_assoc] at ha; exact ⟨a, triple_mul_eq_pathOmega_of_ne_infty hF hsi ha⟩
/-- Nonterminal binary products in the triple case lie in `B ∪ C`, with one factor `e` and the
other in `A`. -/
theorem nonterminal_mul_classification (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {x y : S} (h1 : x * y ≠ pathInfty S hF hsi) (h2 : x * y ≠ pathOmega S hF hsi) :
    (y = pathMiddle S hF hsi htri ∧ x ∈ pathA S hF hsi ∧ x * y ∈ pathB S hF hsi) ∨
      (x = pathMiddle S hF hsi htri ∧ y ∈ pathA S hF hsi ∧ x * y ∈ pathC S hF hsi) := by
  obtain ⟨z, hz | hz⟩ := exists_ne_infty_mul_of_ne hF hsi h1 h2
  · have hy := eq_pathMiddle_of_triple_ne_infty hF hsi htri hz
    exact .inl ⟨hy, ⟨y, z, .inl hz⟩, (mem_pathB_iff hF hsi htri).mpr ⟨x, hy ▸ rfl, z, by
      rw [pathEdge, ← hy]; exact triple_mul_eq_pathOmega_of_ne_infty hF hsi hz⟩⟩
  · rw [← mul_assoc] at hz; have hx := eq_pathMiddle_of_triple_ne_infty hF hsi htri hz
    exact .inr ⟨hx, ⟨z, x, .inr hz⟩, (mem_pathC_iff hF hsi htri).mpr ⟨y, hx ▸ rfl, z, by
      rw [pathEdge, ← hx]; exact triple_mul_eq_pathOmega_of_ne_infty hF hsi hz⟩⟩
/-- Whenever neither factor is the common middle `e`, a binary product can only be `∞` or `ω`. -/
theorem mul_eq_pathInfty_or_pathOmega_of_ne_middle
    (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi) {x y : S}
    (hx : x ≠ pathMiddle S hF hsi htri) (hy : y ≠ pathMiddle S hF hsi htri) :
    x * y = pathInfty S hF hsi ∨ x * y = pathOmega S hF hsi := by
  by_contra hnot; push Not at hnot
  rcases nonterminal_mul_classification hF hsi htri hnot.1 hnot.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
  exacts [hy rfl, hx rfl]
/-- `AA = ∞`: the product of any two elements of `A` equals `∞`. -/
theorem mem_pathA_mul_mem_pathA_eq_infty {a b : S}
    (ha : a ∈ pathA S hF hsi) (hb : b ∈ pathA S hF hsi) : a * b = pathInfty S hF hsi := by
  let _ := isFlatSemiring_of_fRel hF hsi
  have htri : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi :=
    by rcases ha with ⟨r, s, h | h⟩ <;> [exact ⟨a, r, s, h⟩; exact ⟨r, s, a, h⟩]
  let e := pathMiddle S hF hsi htri
  have hc (b1 b2 : Bool) {r s : S}
      (hr : (if b1 then a * e * r else r * e * a) = pathOmega S hF hsi)
      (hs : (if b2 then b * e * s else s * e * b) = pathOmega S hF hsi)
      (hab : a * b = pathOmega S hF hsi) : False := by
    have hv := pathV_sat hF hsi b1 b2 a e r b s
    rw [hr, hs, hab, add_self, add_self] at hv; exact pathOmega_ne_pathInfty hF hsi hv
  have hne_w : a * b ≠ pathOmega S hF hsi := by
    rcases (mem_pathA_iff_exists_pathEdge hF hsi htri).mp ha with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
    rcases (mem_pathA_iff_exists_pathEdge hF hsi htri).mp hb with ⟨s, hs⟩ | ⟨s, hs⟩
    exacts [hc true true hr hs, hc true false hr hs, hc false true hr hs, hc false false hr hs]
  exact (mul_eq_pathInfty_or_pathOmega_of_ne_middle hF hsi htri
    (fun h ↦ (pathPartition_disjoint hF hsi).2.2.1 htri |>.1 (h ▸ ha))
    (fun h ↦ (pathPartition_disjoint hF hsi).2.2.1 htri |>.1 (h ▸ hb))).resolve_right hne_w
/-- `A * e ⊆ B ∪ {∞}` and `e * A ⊆ C ∪ {∞}`. -/
theorem mul_pathMiddle_mem_pathB_or_infty (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    (a : S) : a * pathMiddle S hF hsi htri ∈ pathB S hF hsi ∨
      a * pathMiddle S hF hsi htri = pathInfty S hF hsi :=
  or_iff_not_imp_right.mpr fun h ↦
    (mem_pathB_iff hF hsi htri).mpr ⟨a, rfl, (mul_pathMiddle_ne_infty_iff hF hsi htri a).mp h⟩
theorem pathMiddle_mul_mem_pathC_or_infty (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    (b : S) : pathMiddle S hF hsi htri * b ∈ pathC S hF hsi ∨
      pathMiddle S hF hsi htri * b = pathInfty S hF hsi :=
  or_iff_not_imp_right.mpr fun h ↦
    (mem_pathC_iff hF hsi htri).mpr ⟨b, rfl, (pathMiddle_mul_ne_infty_iff hF hsi htri b).mp h⟩
private lemma pathB_elim {p : S} (hp : p ∈ pathB S hF hsi) :
    ∃ (htri : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi) (a b : S),
      p = a * pathMiddle S hF hsi htri ∧ pathEdge S hF hsi htri a b := by
  rcases hp with ⟨a, b, e, hab, rfl⟩
  have ht : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi :=
    ⟨a, e, b, hab ▸ pathOmega_ne_pathInfty hF hsi⟩
  obtain rfl := eq_pathMiddle_of_triple_ne_infty hF hsi ht (hab ▸ pathOmega_ne_pathInfty hF hsi)
  exact ⟨ht, a, b, rfl, hab⟩
private lemma pathC_elim {q : S} (hq : q ∈ pathC S hF hsi) :
    ∃ (htri : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi) (a b : S),
      q = pathMiddle S hF hsi htri * b ∧ pathEdge S hF hsi htri a b := by
  rcases hq with ⟨a, b, e, hab, rfl⟩
  have ht : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi :=
    ⟨a, e, b, hab ▸ pathOmega_ne_pathInfty hF hsi⟩
  obtain rfl := eq_pathMiddle_of_triple_ne_infty hF hsi ht (hab ▸ pathOmega_ne_pathInfty hF hsi)
  exact ⟨ht, a, b, rfl, hab⟩
/-- Entire `_ * B` column, `C * _` row, `B * (S \ A)`, `(S \ A) * C`, and `e * R = R * e = ∞`. -/
theorem mul_mem_pathB_eq_pathInfty (t : S) {p : S} (hp : p ∈ pathB S hF hsi) :
    t * p = pathInfty S hF hsi := by
  obtain ⟨htri, a, b, rfl, hab⟩ := pathB_elim hF hsi hp; by_contra hne
  have hnw : t * (a * pathMiddle S hF hsi htri) ≠ pathOmega S hF hsi := by
    rw [← mul_assoc]; exact (pathMiddle_props hF hsi htri).2.2.2.2.2 (t * a)
  rcases nonterminal_mul_classification hF hsi htri hne hnw with ⟨hmid, _⟩ | ⟨_, haeA, _⟩
  exacts [(pathPartition_disjoint hF hsi).2.2.1 htri |>.2.1
      (hmid ▸ (mem_pathB_iff hF hsi htri).mpr ⟨a, rfl, b, hab⟩),
    not_mem_pathA_of_eq_mul hF hsi haeA rfl]
theorem mem_pathC_mul_eq_pathInfty {q : S} (hq : q ∈ pathC S hF hsi) (t : S) :
    q * t = pathInfty S hF hsi := by
  obtain ⟨htri, a, b, rfl, hab⟩ := pathC_elim hF hsi hq; by_contra hne
  have hnw : (pathMiddle S hF hsi htri * b) * t ≠ pathOmega S hF hsi := by
    rw [mul_assoc]; exact (pathMiddle_props hF hsi htri).2.2.2.2.1 (b * t)
  rcases nonterminal_mul_classification hF hsi htri hne hnw with ⟨_, hebA, _⟩ | ⟨hmid, _⟩
  exacts [not_mem_pathA_of_eq_mul hF hsi hebA rfl,
    (pathPartition_disjoint hF hsi).2.2.1 htri |>.2.2
      (hmid ▸ (mem_pathC_iff hF hsi htri).mpr ⟨b, rfl, a, hab⟩)]
theorem mem_pathB_mul_eq_pathInfty_of_notMem_pathA {p y : S}
    (hp : p ∈ pathB S hF hsi) (hy : y ∉ pathA S hF hsi) : p * y = pathInfty S hF hsi := by
  obtain ⟨htri, a, b, rfl, hab⟩ := pathB_elim hF hsi hp; by_contra hne
  by_cases hy_e : y = pathMiddle S hF hsi htri
  · rw [hy_e, mul_assoc, (pathMiddle_props hF hsi htri).2.2.1, mul_pathInfty hF hsi] at hne
    exact hne rfl
  rcases mul_eq_pathInfty_or_pathOmega_of_ne_middle hF hsi htri
      (fun h ↦ (pathPartition_disjoint hF hsi).2.2.1 htri |>.2.1
        (h ▸ (mem_pathB_iff hF hsi htri).mpr ⟨a, rfl, b, hab⟩)) hy_e with h0 | hw
  exacts [hne h0, hy (pathEdge_mem_right hF hsi hw)]
theorem mul_mem_pathC_eq_pathInfty_of_notMem_pathA {x q : S}
    (hx : x ∉ pathA S hF hsi) (hq : q ∈ pathC S hF hsi) : x * q = pathInfty S hF hsi := by
  obtain ⟨htri, a, b, rfl, hab⟩ := pathC_elim hF hsi hq; by_contra hne
  by_cases hx_e : x = pathMiddle S hF hsi htri
  · rw [hx_e, ← mul_assoc, (pathMiddle_props hF hsi htri).2.2.1, pathInfty_mul hF hsi] at hne
    exact hne rfl
  rcases mul_eq_pathInfty_or_pathOmega_of_ne_middle hF hsi htri hx_e
      (fun h ↦ (pathPartition_disjoint hF hsi).2.2.1 htri |>.2.2
        (h ▸ (mem_pathC_iff hF hsi htri).mpr ⟨b, rfl, a, hab⟩)) with h0 | hw
  exacts [hne h0, hx (pathEdge_mem_left hF hsi (by rwa [pathEdge, mul_assoc]))]
theorem pathMiddle_mul_mem_pathR (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {r : S} (hr : r ∈ pathR S hF hsi) :
    pathMiddle S hF hsi htri * r = pathInfty S hF hsi ∧
      r * pathMiddle S hF hsi htri = pathInfty S hF hsi := by
  have hr' := (mem_pathR_iff hF hsi htri).mp hr
  refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
  · rcases nonterminal_mul_classification hF hsi htri hne
        ((pathMiddle_props hF hsi htri).2.2.2.2.1 r) with ⟨hre, _⟩ | ⟨_, hrA, _⟩
    exacts [hr'.2.2.1 hre, hr'.2.2.2.1 hrA]
  · rcases nonterminal_mul_classification hF hsi htri hne
        ((pathMiddle_props hF hsi htri).2.2.2.2.2 r) with ⟨_, hrA, _⟩ | ⟨hre, _⟩
    exacts [hr'.2.2.2.1 hrA, hr'.2.2.1 hre]
/-- Properties of `resEdge` (`x * y = ω`): functionality, irreflexivity, no 2-cycles, no 3-edge
walks, and no cycles of any length. -/
theorem resEdge_right_unique {x y z : S} (hxy : resEdge S hF hsi x y)
    (hxz : resEdge S hF hsi x z) : y = z :=
  mul_left_cancel_of_ne_pathInfty hF hsi (hxy.trans hxz.symm)
    (hxy ▸ pathOmega_ne_pathInfty hF hsi)
theorem resEdge_left_unique {x y z : S} (hxz : resEdge S hF hsi x z)
    (hyz : resEdge S hF hsi y z) : x = y :=
  mul_right_cancel_of_ne_pathInfty hF hsi (hxz.trans hyz.symm)
    (hxz ▸ pathOmega_ne_pathInfty hF hsi)
theorem not_resEdge_self (x : S) : ¬ resEdge S hF hsi x x := fun h ↦
  pathOmega_ne_pathInfty hF hsi (h.symm.trans (sq_eq_pathInfty hF hsi x))
theorem not_resEdge_walk_three {x y z t : S} (h1 : resEdge S hF hsi x y)
    (h2 : resEdge S hF hsi y z) (h3 : resEdge S hF hsi z t) : False := by
  let _ := isFlatSemiring_of_fRel hF hsi; have hz := pathZ_sat hF hsi x y z t
  rw [resEdge] at h1 h2 h3; rw [h1, h2, h3, add_self, add_self] at hz
  exact pathOmega_ne_pathInfty hF hsi hz
theorem not_resEdge_two_cycle {x y : S}
    (h1 : resEdge S hF hsi x y) (h2 : resEdge S hF hsi y x) : False :=
  not_resEdge_walk_three hF hsi h1 h2 h1
theorem not_resEdge_transGen_self (x : S) : ¬ Relation.TransGen (resEdge S hF hsi) x x := by
  have hle2 : ∀ {u v : S}, Relation.TransGen (resEdge S hF hsi) u v →
      resEdge S hF hsi u v ∨ ∃ w : S, resEdge S hF hsi u w ∧ resEdge S hF hsi w v := fun h ↦ by
    induction h with | single huv => exact .inl huv | tail _ hzv ih =>
      rcases ih with huv | ⟨w, huw, hwz⟩
      exacts [.inr ⟨_, huv, hzv⟩, (not_resEdge_walk_three hF hsi huw hwz hzv).elim]
  intro h; rcases hle2 h with hx | ⟨u, hxu, hux⟩
  exacts [not_resEdge_self hF hsi x hx, not_resEdge_two_cycle hF hsi hxu hux]
/-- Exclude two-edge `⇝`-walks starting or ending at an element of `A`. -/
theorem not_resEdge_walk_two_of_mem_pathA {a b d : S} (ha : a ∈ pathA S hF hsi) :
    (resEdge S hF hsi a b → resEdge S hF hsi b d → False) ∧
    (resEdge S hF hsi d b → resEdge S hF hsi b a → False) := by
  let _ := isFlatSemiring_of_fRel hF hsi
  have htri : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi :=
    by rcases ha with ⟨r, s, h | h⟩ <;> [exact ⟨a, r, s, h⟩; exact ⟨r, s, a, h⟩]
  have hc (b1 fwd : Bool) {r : S} (hr : (if b1 then a * pathMiddle S hF hsi htri * r
        else r * pathMiddle S hF hsi htri * a) = pathOmega S hF hsi)
      (h1 : (if fwd then a * b else d * b) = pathOmega S hF hsi)
      (h2 : (if fwd then b * d else b * a) = pathOmega S hF hsi) : False := by
    have hp := pathP_sat hF hsi b1 fwd a (pathMiddle S hF hsi htri) r b d
    rw [hr, h1, h2, add_self, add_self] at hp; exact pathOmega_ne_pathInfty hF hsi hp
  refine ⟨fun hab hbd ↦ ?_, fun hdb hba ↦ ?_⟩ <;>
    rcases (mem_pathA_iff_exists_pathEdge hF hsi htri).mp ha with ⟨r, hr⟩ | ⟨r, hr⟩
  exacts [hc true true hr hab hbd, hc false true hr hab hbd,
    hc true false hr hdb hba, hc false false hr hdb hba]
/-- Attached `R`-leaves: incoming `r ⇝ a` forces `a` to have no incoming `→`-edge and `r` to have
no other `⇝`-edges; dually for outgoing `a ⇝ r`. -/
theorem incoming_leaf_props (htri : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi)
    {r a : S} (hr : r ∈ pathR S hF hsi) (ha : a ∈ pathA S hF hsi) (hra : resEdge S hF hsi r a) :
    (∀ b : S, ¬ pathEdge S hF hsi htri b a) ∧
      (∀ x : S, ¬ resEdge S hF hsi x r) ∧ (∀ y : S, resEdge S hF hsi r y → y = a) :=
  ⟨fun b hba ↦ ((mem_pathR_iff hF hsi htri).mp hr).2.2.2.2.1
      (resEdge_left_unique hF hsi hra hba ▸ (mem_pathB_iff hF hsi htri).mpr ⟨b, rfl, a, hba⟩),
   fun _ hxr ↦ (not_resEdge_walk_two_of_mem_pathA hF hsi ha).2 hxr hra,
   fun _ hry ↦ resEdge_right_unique hF hsi hry hra⟩
theorem outgoing_leaf_props (htri : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi)
    {a r : S} (ha : a ∈ pathA S hF hsi) (hr : r ∈ pathR S hF hsi) (har : resEdge S hF hsi a r) :
    (∀ b : S, ¬ pathEdge S hF hsi htri a b) ∧
      (∀ y : S, ¬ resEdge S hF hsi r y) ∧ (∀ x : S, resEdge S hF hsi x r → x = a) :=
  ⟨fun b hab ↦ ((mem_pathR_iff hF hsi htri).mp hr).2.2.2.2.2
      (resEdge_right_unique hF hsi har (by rw [resEdge, ← mul_assoc]; exact hab) ▸
        (mem_pathC_iff hF hsi htri).mpr ⟨b, rfl, a, hab⟩),
   fun _ hry ↦ (not_resEdge_walk_two_of_mem_pathA hF hsi ha).1 har hry,
   fun _ hxr ↦ resEdge_left_unique hF hsi hxr har⟩
/-- Every `r ∈ R` has an incident `⇝`-edge (`r ⇝ x` or `x ⇝ r`). -/
theorem exists_resEdge_of_mem_pathR (htri : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi)
    {r : S} (hr : r ∈ pathR S hF hsi) :
    ∃ x : S, resEdge S hF hsi r x ∨ resEdge S hF hsi x r := by
  have hr' := (mem_pathR_iff hF hsi htri).mp hr
  obtain ⟨x, hx | hx⟩ := exists_ne_infty_mul_of_ne hF hsi hr'.1 hr'.2.1 <;>
    by_cases hxe : x = pathMiddle S hF hsi htri
  exacts [absurd (hxe ▸ (pathMiddle_mul_mem_pathR hF hsi htri hr).2) hx,
    ⟨x, .inl ((mul_eq_pathInfty_or_pathOmega_of_ne_middle hF hsi htri
      hr'.2.2.1 hxe).resolve_left hx)⟩,
    absurd (hxe ▸ (pathMiddle_mul_mem_pathR hF hsi htri hr).1) hx,
    ⟨x, .inr ((mul_eq_pathInfty_or_pathOmega_of_ne_middle hF hsi htri
      hxe hr'.2.2.1).resolve_left hx)⟩]
theorem isNonLeafPathR_closed (htri : ∃ u v w : S, u * v * w ≠ pathInfty S hF hsi)
    {r x : S} (hr : IsNonLeafPathR S hF hsi r) :
    (resEdge S hF hsi r x → IsNonLeafPathR S hF hsi x) ∧
      (resEdge S hF hsi x r → IsNonLeafPathR S hF hsi x) := by
  have hrA : r ∉ pathA S hF hsi := ((mem_pathR_iff hF hsi htri).mp hr.1).2.2.2.1
  have hnw := pathOmega_ne_pathInfty hF hsi
  have hx_mem y (hy : resEdge S hF hsi r y ∨ resEdge S hF hsi y r) : y ∈ pathR S hF hsi := by
    have hf (h1 : r * y = pathInfty S hF hsi) (h2 : y * r = pathInfty S hF hsi) :
        y ∈ pathR S hF hsi :=
      (hnw (hy.elim (fun h ↦ h.symm.trans h1) (fun h ↦ h.symm.trans h2))).elim
    rcases partition_of_triple hF hsi htri y with rfl | rfl | rfl | hyA | hyB | hyC | hyR
    exacts [hf (mul_pathInfty hF hsi r) (pathInfty_mul hF hsi r),
      hf (mul_pathOmega hF hsi r) (pathOmega_mul hF hsi r),
      hf (pathMiddle_mul_mem_pathR hF hsi htri hr.1).2
        (pathMiddle_mul_mem_pathR hF hsi htri hr.1).1,
      hy.elim (fun h ↦ ((hr.2 y hyA).1 h).elim) (fun h ↦ ((hr.2 y hyA).2 h).elim),
      hf (mul_mem_pathB_eq_pathInfty hF hsi r hyB)
        (mem_pathB_mul_eq_pathInfty_of_notMem_pathA hF hsi hyB hrA),
      hf (mul_mem_pathC_eq_pathInfty_of_notMem_pathA hF hsi hrA hyC)
        (mem_pathC_mul_eq_pathInfty hF hsi hyC r), hyR]
  refine ⟨fun hrx ↦ ⟨hx_mem x (.inl hrx), fun a ha ↦
      ⟨fun hxa ↦ (not_resEdge_walk_two_of_mem_pathA hF hsi ha).2 hrx hxa,
       fun hax ↦ hrA (resEdge_left_unique hF hsi hrx hax ▸ ha)⟩⟩,
    fun hxr ↦ ⟨hx_mem x (.inr hxr), fun a ha ↦
      ⟨fun hxa ↦ hrA (resEdge_right_unique hF hsi hxr hxa ▸ ha),
       fun hax ↦ (not_resEdge_walk_two_of_mem_pathA hF hsi ha).1 hax hxr⟩⟩⟩
end StructureAndTable

section DigraphHelpers
variable {S : Type u}
private lemma eqvGen_invariant {α : Type*} {R : α → α → Prop} {P : α → Prop}
    (hR : ∀ x y, R x y → (P x ↔ P y)) {x y : α} (h : Relation.EqvGen R x y) : P x ↔ P y := by
  induction h with
  | rel _ _ h => exact hR _ _ h | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
private lemma exists_initial_of_finite_acyclic {C : Set S} (hfin : C.Finite) (hne : C.Nonempty)
    {E : S → S → Prop} (hclosed : ∀ x ∈ C, ∀ y, E y x → y ∈ C)
    (hacyc : ∀ x ∈ C, ¬ Relation.TransGen E x x) : ∃ a₀ ∈ C, ∀ x : S, ¬ E x a₀ := by
  classical
  by_contra hno; push Not at hno; have _ : Finite C := hfin.to_subtype
  let pred : C → C := fun x ↦ ⟨(hno x.1 x.2).choose, hclosed x.1 x.2 _ (hno x.1 x.2).choose_spec⟩
  obtain ⟨x₀⟩ := hne.to_subtype
  have hni := not_injective_infinite_finite (fun n : ℕ ↦ pred^[n] x₀)
  rw [Function.Injective] at hni; push Not at hni; obtain ⟨i, j, hij_eq, hij_ne⟩ := hni
  wlog hlt : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (not_lt.mp hlt) hij_ne.symm)
  have hwalk (m : ℕ) (hm : 1 ≤ m) (y : C) : Relation.TransGen E (pred^[m] y).1 y.1 := by
    induction m with
    | zero => omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hp := (hno (pred^[k] y).1 (pred^[k] y).2).choose_spec
      rcases Nat.eq_zero_or_pos k with rfl | hk; exacts [.single hp, .head hp (ih hk)]
  have hcyc := hwalk (j - i) (by omega) (pred^[i] x₀)
  have hcyc_eq : pred^[j - i] (pred^[i] x₀) = pred^[i] x₀ := by
    rw [← Function.iterate_add_apply, show j - i + i = j by omega, hij_eq]
  rw [hcyc_eq] at hcyc; exact hacyc (pred^[i] x₀).1 (pred^[i] x₀).2 hcyc
private noncomputable def walkList (E : S → S → Prop) (a : S) : ℕ → List S
  | 0 => [a]
  | n + 1 => by classical exact if h : ∃ y, E a y then a :: walkList E h.choose n else [a]
private lemma walkList_props (E : S → S → Prop) (a : S) (n : ℕ) :
    0 < (walkList E a n).length ∧ (∀ h : 0 < (walkList E a n).length, (walkList E a n)[0] = a) ∧
    (∀ i (hi : i + 1 < (walkList E a n).length), E (walkList E a n)[i] (walkList E a n)[i + 1]) ∧
    (∀ (_ : (walkList E a n).length ≤ n) (_ : 0 < (walkList E a n).length),
      ∀ y, ¬ E (walkList E a n)[(walkList E a n).length - 1] y) := by
  classical
  induction n generalizing a with
  | zero => exact ⟨by simp [walkList], fun _ ↦ rfl, fun _ hi ↦ by simp [walkList] at hi,
      fun hle ↦ by simp [walkList] at hle⟩
  | succ m ih =>
    dsimp only [walkList]; split_ifs with hex
    · obtain ⟨hpos, hhead, hadj, hterm⟩ := ih hex.choose
      refine ⟨by simp, fun _ ↦ rfl, fun | 0, _ => ?_ | j + 1, hi => ?_, fun hle _ y ↦ ?_⟩
      · simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hhead hpos] using
          hex.choose_spec
      · exact hadj j (by simp only [List.length_cons] at hi; omega)
      · simp only [show (a :: walkList E hex.choose m).length - 1 =
          ((walkList E hex.choose m).length - 1) + 1 by simp only [List.length_cons]; omega,
          List.getElem_cons_succ]
        exact hterm (by simp only [List.length_cons] at hle; omega) hpos y
    · exact ⟨by simp, fun _ ↦ rfl, fun _ hi ↦ by simp at hi, fun _ _ y hy ↦ hex ⟨y, hy⟩⟩
private lemma list_transGen_of_lt {E : S → S → Prop} {l : List S}
    (hadj : ∀ i (hi : i + 1 < l.length), E l[i] l[i + 1])
    {i j : ℕ} (hij : i < j) (hj : j < l.length) : Relation.TransGen E l[i] l[j] := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    exacts [.single (hadj i hj), .tail (ih hlt (by omega)) (hadj k hj)]
/-- Every finite acyclic connected component of a functional digraph (`indeg ≤ 1`, `outdeg ≤ 1`)
is a directed path `p 0 → p 1 → ... → p k` with unique initial vertex `p 0` and unique terminal
vertex `p ⟨k, _⟩`. -/
theorem finite_acyclic_functional_component_is_path {C : Set S} (hfin : C.Finite)
    (hne : C.Nonempty) (E : S → S → Prop)
    (hclosed : ∀ x ∈ C, ∀ y, (E x y → y ∈ C) ∧ (E y x → y ∈ C))
    (hconn : ∀ x ∈ C, ∀ y ∈ C, Relation.EqvGen E x y)
    (hOut : ∀ x y z, E x y → E x z → y = z) (hIn : ∀ x y z, E x z → E y z → x = y)
    (hacyc : ∀ x ∈ C, ¬ Relation.TransGen E x x) :
    ∃ (k : ℕ) (p : Fin (k + 1) → S),
      Function.Injective p ∧ Set.range p = C ∧
      (∀ i : Fin k, E (p i.castSucc) (p i.succ)) ∧ (∀ x : S, ¬ E x (p 0)) ∧
      (∀ y : S, ¬ E (p ⟨k, Nat.lt_succ_self k⟩) y) ∧
      (∀ a ∈ C, (∀ x, ¬ E x a) → a = p 0) ∧
      (∀ b ∈ C, (∀ y, ¬ E b y) → b = p ⟨k, Nat.lt_succ_self k⟩) := by
  classical
  obtain ⟨a₀, ha₀C, ha₀_init⟩ :=
    exists_initial_of_finite_acyclic hfin hne (fun x hx y hyx ↦ (hclosed x hx y).2 hyx) hacyc
  let Reach := {y : S | Relation.ReflTransGen E a₀ y}
  have hReach_sub : Reach ⊆ C := fun y hy ↦ by
    induction hy with | refl => exact ha₀C | tail _ h ih => exact (hclosed _ ih _).1 h
  have hC_sub : C ⊆ Reach := fun y hy ↦ (eqvGen_invariant (P := (· ∈ Reach)) (fun u v huv ↦
    ⟨fun hu ↦ .tail hu huv, fun hv ↦ by
      rcases Relation.ReflTransGen.cases_tail hv with rfl | ⟨w, hw, hwv⟩
      exacts [(ha₀_init u huv).elim, (hIn u w v huv hwv) ▸ hw]⟩)
    (hconn a₀ ha₀C y hy)).mp .refl
  have _ : Finite C := hfin.to_subtype; let _ := Fintype.ofFinite C
  let l := walkList E a₀ (Fintype.card C); have hl_props := walkList_props E a₀ (Fintype.card C)
  change 0 < l.length ∧ (∀ h : 0 < l.length, l[0] = a₀) ∧
    (∀ i (hi : i + 1 < l.length), E l[i] l[i + 1]) ∧
    (∀ (_ : l.length ≤ Fintype.card C) (_ : 0 < l.length), ∀ y, ¬ E l[l.length - 1] y) at hl_props
  obtain ⟨hl_pos, hl0, hl_adj, hl_term⟩ := hl_props
  have hl_mem i (hi : i < l.length) : l[i] ∈ C := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos; · exact (hl0 hi).symm ▸ ha₀C
    have htg := list_transGen_of_lt hl_adj hipos hi; rw [hl0 hl_pos] at htg
    exact hReach_sub htg.to_reflTransGen
  let f : Fin l.length → C := fun i ↦ ⟨l[i.1], hl_mem i.1 i.2⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by_contra fun hne ↦ by
    have hv : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (Ne.symm hv) (lt_of_le_of_ne (not_lt.mp hlt) hv.symm)
    have htg := list_transGen_of_lt hl_adj hlt j.2
    rw [show l[i.1] = l[j.1] from congrArg Subtype.val hij] at htg
    exact hacyc l[j.1] (hl_mem j.1 j.2) htg
  have hl_le : l.length ≤ Fintype.card C := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  let k := l.length - 1; let p : Fin (k + 1) → S := fun i ↦ l[i.1]'(by omega)
  have hp0 : p 0 = a₀ := hl0 hl_pos
  have hp_edge (i : Fin k) : E (p i.castSucc) (p i.succ) := hl_adj i.1 (by have := i.isLt; omega)
  have hp_last : ∀ y : S, ¬ E (p ⟨k, Nat.lt_succ_self k⟩) y := hl_term hl_le hl_pos
  have hrange : Set.range p = C := Set.Subset.antisymm
    (fun _ ⟨i, hi⟩ ↦ hi ▸ hl_mem i.1 (by have := i.isLt; omega)) fun y hy ↦ by
      have hyR := hC_sub hy; clear hy; induction hyR with
      | refl => exact ⟨0, hp0⟩
      | @tail z w _ hzw ih =>
        obtain ⟨i, rfl⟩ := ih; have hi_lt := i.isLt
        have hik : i.1 < k := by_contra fun hnot ↦ hp_last w
          ((Fin.ext (by dsimp; omega) : i = ⟨k, Nat.lt_succ_self k⟩) ▸ hzw)
        exact ⟨⟨i.1 + 1, by omega⟩, hOut _ _ _ (hp_edge ⟨i.1, hik⟩) hzw⟩
  refine ⟨k, p, fun i j hij ↦ Fin.ext (congrArg (Fin.val : Fin l.length → ℕ)
      (hf_inj (a₁ := ⟨i.1, by have := i.isLt; omega⟩) (a₂ := ⟨j.1, by have := j.isLt; omega⟩)
        (Subtype.ext hij))), hrange, hp_edge, by simpa only [hp0] using ha₀_init, hp_last, ?_, ?_⟩
  · intro a ha ha_init; obtain ⟨i, rfl⟩ := hrange.symm ▸ ha
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos; · exact congrArg p (Fin.ext hi0)
    let j : Fin k := ⟨i.1 - 1, by have := i.isLt; omega⟩
    exact (ha_init (p j.castSucc) ((Fin.ext (by simp [j]; omega) : j.succ = i) ▸ hp_edge j)).elim
  · intro b hb hb_term; obtain ⟨i, rfl⟩ := hrange.symm ▸ hb
    by_cases hik : i.1 = k; · exact congrArg p (Fin.ext hik)
    have := i.isLt; exact (hb_term (p ⟨i.1 + 1, by omega⟩) (hp_edge ⟨i.1, by omega⟩)).elim
private lemma eqvGen_component_is_path [Finite S] (E : S → S → Prop) (x₀ : S)
    (hOut : ∀ x y z, E x y → E x z → y = z) (hIn : ∀ x y z, E x z → E y z → x = y)
    (hacyc : ∀ x ∈ {x : S | Relation.EqvGen E x₀ x}, ¬ Relation.TransGen E x x) :
    ∃ (k : ℕ) (p : Fin (k + 1) → S),
      Function.Injective p ∧ Set.range p = {x : S | Relation.EqvGen E x₀ x} ∧
      (∀ i : Fin k, E (p i.castSucc) (p i.succ)) ∧
      (∀ x : S, ¬ E x (p 0)) ∧ (∀ y : S, ¬ E (p ⟨k, Nat.lt_succ_self k⟩) y) :=
  let ⟨k, p, h1, h2, h3, h4, h5, _, _⟩ :=
    finite_acyclic_functional_component_is_path (Set.toFinite _) ⟨x₀, Relation.EqvGen.refl x₀⟩ E
      (fun _ hx _ ↦ ⟨fun h ↦ Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ h),
        fun h ↦ Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.symm _ _ (.rel _ _ h))⟩)
      (fun _ hx _ hy ↦ Relation.EqvGen.trans _ _ _ (.symm _ _ hx) hy) hOut hIn hacyc
  ⟨k, p, h1, h2, h3, h4, h5⟩
end DigraphHelpers

section ComponentTheorems
variable {S : Type u} [AddIdempSemiring S]
  (hF : ∀ e ∈ fRelAxioms, SatisfiesEquation S e.2.1 e.2.2)
  (hsi : IsSubdirectlyIrreducible addIdempSemiring S)
/-- Every finite acyclic connected component of `(pathA, pathEdge)` is a directed path
`p 0 → p 1 → ... → p k` (`1 ≤ k`) with unique initial and terminal vertices, and any attached
`R`-leaves occur at most once at `p 0` (incoming) and `p ⟨k, _⟩` (outgoing). -/
theorem pathA_acyclic_component_is_path [Finite S]
    (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {a₀ : S} (ha₀ : a₀ ∈ pathA S hF hsi)
    (C : Set S) (hC_eq : C = {x : S | Relation.EqvGen (pathEdge S hF hsi htri) a₀ x})
    (hacyc : ∀ x ∈ C, ¬ Relation.TransGen (pathEdge S hF hsi htri) x x) :
    ∃ (k : ℕ) (p : Fin (k + 1) → S),
      1 ≤ k ∧ Function.Injective p ∧ Set.range p = C ∧
      (∀ i : Fin k, pathEdge S hF hsi htri (p i.castSucc) (p i.succ)) ∧
      (∀ x : S, ¬ pathEdge S hF hsi htri x (p 0)) ∧
      (∀ y : S, ¬ pathEdge S hF hsi htri (p ⟨k, Nat.lt_succ_self k⟩) y) ∧
      (∀ r₁ r₂ : S, r₁ ∈ pathR S hF hsi → r₂ ∈ pathR S hF hsi →
        resEdge S hF hsi r₁ (p 0) → resEdge S hF hsi r₂ (p 0) → r₁ = r₂) ∧
      (∀ r₁ r₂ : S, r₁ ∈ pathR S hF hsi → r₂ ∈ pathR S hF hsi →
        resEdge S hF hsi (p ⟨k, Nat.lt_succ_self k⟩) r₁ →
        resEdge S hF hsi (p ⟨k, Nat.lt_succ_self k⟩) r₂ → r₁ = r₂) := by
  subst hC_eq
  obtain ⟨k, p, hinj, hrange, hedges, hinit, hterm⟩ := eqvGen_component_is_path
    (pathEdge S hF hsi htri) a₀ (fun _ _ _ ↦ pathEdge_right_unique hF hsi htri)
    (fun _ _ _ ↦ pathEdge_left_unique hF hsi htri) hacyc
  have hp0 : p 0 ∈ pathA S hF hsi := (eqvGen_invariant (P := (· ∈ pathA S hF hsi))
    (fun _ _ h ↦ ⟨fun _ ↦ pathEdge_mem_right hF hsi h, fun _ ↦ pathEdge_mem_left hF hsi h⟩)
    (show p 0 ∈ {x : S | Relation.EqvGen (pathEdge S hF hsi htri) a₀ x} from
      hrange ▸ ⟨0, rfl⟩)).mp ha₀
  have hk_pos : 1 ≤ k := by_contra fun hk0 ↦ by
    have hkeq : k = 0 := by omega
    rcases (mem_pathA_iff_exists_pathEdge hF hsi htri).mp hp0 with ⟨b, hb⟩ | ⟨b, hb⟩
    exacts [hterm b (hkeq ▸ hb), hinit b hb]
  exact ⟨k, p, hk_pos, hinj, hrange, hedges, hinit, hterm,
    fun _ _ _ _ ↦ resEdge_left_unique hF hsi, fun _ _ _ _ ↦ resEdge_right_unique hF hsi⟩
private lemma resEdge_component_is_short_path [Finite S] (x₀ : S) (P : S → Prop) (hP : P x₀)
    (hclosed : ∀ x y, resEdge S hF hsi x y → (P x ↔ P y))
    (hEdge : ∀ x, P x → ∃ y, resEdge S hF hsi x y ∨ resEdge S hF hsi y x) :
    ∃ (k : ℕ) (p : Fin (k + 1) → S),
      1 ≤ k ∧ k ≤ 2 ∧ Function.Injective p ∧
      Set.range p = {x : S | Relation.EqvGen (resEdge S hF hsi) x₀ x} ∧
      (∀ i : Fin k, resEdge S hF hsi (p i.castSucc) (p i.succ)) ∧
      (∀ x : S, ¬ resEdge S hF hsi x (p 0)) ∧
      (∀ y : S, ¬ resEdge S hF hsi (p ⟨k, Nat.lt_succ_self k⟩) y) := by
  obtain ⟨k, p, hinj, hrange, hedges, hinit, hterm⟩ := eqvGen_component_is_path
    (resEdge S hF hsi) x₀ (fun _ _ _ ↦ resEdge_right_unique hF hsi)
    (fun _ _ _ ↦ resEdge_left_unique hF hsi) (fun x _ ↦ not_resEdge_transGen_self hF hsi x)
  have hp0 : P (p 0) := (eqvGen_invariant hclosed
    (show p 0 ∈ {x : S | Relation.EqvGen (resEdge S hF hsi) x₀ x} from hrange ▸ ⟨0, rfl⟩)).mp hP
  have hk_pos : 1 ≤ k := by_contra fun hk0 ↦ by
    have hkeq : k = 0 := by omega
    obtain ⟨y, hy | hy⟩ := hEdge (p 0) hp0 <;> [exact hterm y (hkeq ▸ hy); exact hinit y hy]
  have hk_le : k ≤ 2 := by_contra fun hk3 ↦ not_resEdge_walk_three hF hsi
    (hedges ⟨0, by omega⟩) (hedges ⟨1, by omega⟩) (hedges ⟨2, by omega⟩)
  exact ⟨k, p, hk_pos, hk_le, hinj, hrange, hedges, hinit, hterm⟩
/-- Every connected component of non-leaf `pathR` under `resEdge` is a 1- or 2-edge directed
path. -/
theorem nonleaf_pathR_component_is_short_path [Finite S]
    (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {r₀ : S} (hr₀ : IsNonLeafPathR S hF hsi r₀) :
    ∃ (k : ℕ) (p : Fin (k + 1) → S),
      1 ≤ k ∧ k ≤ 2 ∧ Function.Injective p ∧
      Set.range p = {x : S | Relation.EqvGen (resEdge S hF hsi) r₀ x} ∧
      (∀ i : Fin k, resEdge S hF hsi (p i.castSucc) (p i.succ)) ∧
      (∀ x : S, ¬ resEdge S hF hsi x (p 0)) ∧
      (∀ y : S, ¬ resEdge S hF hsi (p ⟨k, Nat.lt_succ_self k⟩) y) :=
  resEdge_component_is_short_path hF hsi r₀ (IsNonLeafPathR S hF hsi) hr₀
    (fun _ _ h ↦ ⟨fun hx ↦ (isNonLeafPathR_closed hF hsi htri hx).1 h,
      fun hy ↦ (isNonLeafPathR_closed hF hsi htri hy).2 h⟩)
    (fun _ hx ↦ exists_resEdge_of_mem_pathR hF hsi htri hx.1)
theorem sameComponent_refl (x : S) : sameComponent S hF hsi x x := Relation.EqvGen.refl x
theorem sameComponent_symm {x y : S} (h : sameComponent S hF hsi x y) :
    sameComponent S hF hsi y x := Relation.EqvGen.symm x y h
theorem sameComponent_trans {x y z : S} (h1 : sameComponent S hF hsi x y)
    (h2 : sameComponent S hF hsi y z) : sameComponent S hF hsi x z :=
  Relation.EqvGen.trans x y z h1 h2
/-- Two elements of `A` lie in the same `CompStep`-component iff they lie in the same
`pathEdge`-component of `A`. -/
theorem sameComponent_pathA_iff (htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {a b : S} (ha : a ∈ pathA S hF hsi) (hb : b ∈ pathA S hF hsi) :
    sameComponent S hF hsi a b ↔ Relation.EqvGen (pathEdge S hF hsi htri) a b := by
  constructor
  · let e := pathMiddle S hF hsi htri
    let anchor (x c : S) : Prop := (x ∈ pathA S hF hsi ∧ x = c) ∨
      (∃ d : S, pathEdge S hF hsi htri c d ∧ x = c * e) ∨
      (∃ d : S, pathEdge S hF hsi htri d c ∧ x = e * c) ∨
      (x ∈ pathR S hF hsi ∧ c ∈ pathA S hF hsi ∧ (resEdge S hF hsi x c ∨ resEdge S hF hsi c x))
    let K (x : S) : Prop := ∃ c : S, Relation.EqvGen (pathEdge S hF hsi htri) a c ∧ anchor x c
    have hdis := pathPartition_disjoint hF hsi
    have memB {u v} (h : pathEdge S hF hsi htri u v) : u * e ∈ pathB S hF hsi :=
      (mem_pathB_iff hF hsi htri).mpr ⟨_, rfl, _, h⟩
    have memC {u v} (h : pathEdge S hF hsi htri u v) : e * v ∈ pathC S hF hsi :=
      (mem_pathC_iff hF hsi htri).mpr ⟨_, rfl, _, h⟩
    have memR_not {u} (h : u ∈ pathR S hF hsi) := (mem_pathR_iff hF hsi htri).mp h |>.2.2.2
    have hanc_uniq {x c₁ c₂} (h1 : anchor x c₁) (h2 : anchor x c₂) : c₁ = c₂ := by
      have dAB := Set.disjoint_left.mp hdis.2.2.2.1
      have dAC := Set.disjoint_left.mp hdis.2.2.2.2.1
      have dBC := Set.disjoint_left.mp hdis.2.2.2.2.2
      rcases h1 with ⟨hxA1, rfl⟩ | ⟨_, hd₁, rfl⟩ | ⟨_, hd₁, rfl⟩ | ⟨hxR1, hc₁A, hx1⟩ <;>
      rcases h2 with ⟨hxA2, hx2⟩ | ⟨_, hd₂, hx2⟩ | ⟨_, hd₂, hx2⟩ | ⟨hxR2, hc₂A, hx2⟩
      exacts [hx2, (dAB hxA1 (hx2 ▸ memB hd₂)).elim, (dAC hxA1 (hx2 ▸ memC hd₂)).elim,
        ((memR_not hxR2).1 hxA1).elim, (dAB hxA2 (memB hd₁)).elim,
        mul_pathMiddle_inj hF hsi hx2 ((mul_pathMiddle_ne_infty_iff hF hsi htri _).mpr ⟨_, hd₁⟩),
        (dBC (memB hd₁) (hx2 ▸ memC hd₂)).elim, ((memR_not hxR2).2.1 (memB hd₁)).elim,
        (dAC hxA2 (memC hd₁)).elim, (dBC (hx2 ▸ memB hd₂) (memC hd₁)).elim,
        pathMiddle_mul_inj hF hsi hx2 ((pathMiddle_mul_ne_infty_iff hF hsi htri _).mpr ⟨_, hd₁⟩),
        ((memR_not hxR2).2.2 (memC hd₁)).elim, ((memR_not hxR1).1 hxA2).elim,
        ((memR_not hxR1).2.1 (hx2 ▸ memB hd₂)).elim, ((memR_not hxR1).2.2 (hx2 ▸ memC hd₂)).elim,
        (by rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
            exacts [resEdge_right_unique hF hsi h1 h2,
              ((not_resEdge_walk_two_of_mem_pathA hF hsi hc₂A).1 h2 h1).elim,
              ((not_resEdge_walk_two_of_mem_pathA hF hsi hc₁A).1 h1 h2).elim,
              resEdge_left_unique hF hsi h1 h2])]
    have hK_anc {x c} (hxc : anchor x c) : K x ↔ Relation.EqvGen (pathEdge S hF hsi htri) a c :=
      ⟨by rintro ⟨c', h1, h2⟩; rw [hanc_uniq h2 hxc] at h1; exact h1, fun h ↦ ⟨c, h, hxc⟩⟩
    have hK_step x y (hxy : CompStep S hF hsi x y) : K x ↔ K y := by
      rcases hxy with ⟨_, hed⟩ | ⟨_, b', hvb, rfl⟩ | ⟨_, a', hav, rfl⟩ | ⟨hx, hy, hxy⟩
      · rw [hK_anc (.inl ⟨pathEdge_mem_left hF hsi hed, rfl⟩),
          hK_anc (.inl ⟨pathEdge_mem_right hF hsi hed, rfl⟩)]
        exact ⟨(.trans _ _ _ · (.rel _ _ hed)), (.trans _ _ _ · (.symm _ _ (.rel _ _ hed)))⟩
      · rw [hK_anc (.inr (.inl ⟨b', hvb, rfl⟩)),
          hK_anc (.inl ⟨pathEdge_mem_left hF hsi hvb, rfl⟩)]
      · rw [hK_anc (.inr (.inr (.inl ⟨a', hav, rfl⟩))),
          hK_anc (.inl ⟨pathEdge_mem_right hF hsi hav, rfl⟩)]
      · rcases hx with hxR | hxA <;> rcases hy with hyR | hyA
        · have hno z (hzR : z ∈ pathR S hF hsi)
              (hzy : resEdge S hF hsi z y ∨ resEdge S hF hsi x z) c (hc : anchor z c) :
              False := by
            rcases hc with ⟨hzA, _⟩ | ⟨_, hd, rfl⟩ | ⟨_, hd, rfl⟩ | ⟨_, hcA, hzc | hcz⟩
            exacts [(memR_not hzR).1 hzA, (memR_not hzR).2.1 (memB hd),
              (memR_not hzR).2.2 (memC hd),
              hzy.elim (fun h ↦ (memR_not hyR).1 (resEdge_right_unique hF hsi h hzc ▸ hcA))
                (fun h ↦ (not_resEdge_walk_two_of_mem_pathA hF hsi hcA).2 h hzc),
              hzy.elim (fun h ↦ (not_resEdge_walk_two_of_mem_pathA hF hsi hcA).1 hcz h)
                (fun h ↦ (memR_not hxR).1 (resEdge_left_unique hF hsi h hcz ▸ hcA))]
          exact ⟨fun ⟨c, _, hc⟩ ↦ (hno x hxR (.inl hxy) c hc).elim,
            fun ⟨c, _, hc⟩ ↦ (hno y hyR (.inr hxy) c hc).elim⟩
        · rw [hK_anc (.inr (.inr (.inr ⟨hxR, hyA, .inl hxy⟩))), hK_anc (.inl ⟨hyA, rfl⟩)]
        · rw [hK_anc (.inl ⟨hxA, rfl⟩), hK_anc (.inr (.inr (.inr ⟨hyR, hxA, .inr hxy⟩)))]
        · rw [resEdge, mem_pathA_mul_mem_pathA_eq_infty hF hsi hxA hyA] at hxy
          exact (pathOmega_ne_pathInfty hF hsi hxy.symm).elim
    intro h; exact (hK_anc (.inl ⟨hb, rfl⟩)).mp
      ((eqvGen_invariant hK_step h).mp ((hK_anc (.inl ⟨ha, rfl⟩)).mpr (.refl a)))
  · intro h; clear ha hb; induction h with
    | refl => exact sameComponent_refl hF hsi _ | rel u v h => exact .rel u v (.inl ⟨htri, h⟩)
    | symm _ _ _ ih => exact sameComponent_symm hF hsi ih
    | trans _ _ _ _ _ ih1 ih2 => exact sameComponent_trans hF hsi ih1 ih2
/-- Step 5 of `lem:path-components` (no nonabsorbing triple): every nonabsorbing binary product
equals `ω`, every element outside `{∞, ω}` lies on a `⇝`-edge, and every component of
`(S \ {∞, ω}, ⇝)` is a 1- or 2-edge directed path. -/
theorem mul_eq_pathOmega_of_not_triple
    (htri : ¬ ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {x y : S} (h : x * y ≠ pathInfty S hF hsi) : resEdge S hF hsi x y :=
  eq_pathOmega_of_isTerminal hF hsi ⟨h, fun z ↦
    ⟨by_contra fun h0 ↦ htri ⟨x, y, z, h0⟩,
     by_contra fun h0 ↦ htri ⟨z, x, y, by rwa [mul_assoc]⟩⟩⟩
/-- Products of elements from distinct components are `∞`, apart from interactions with `e`. -/
theorem mul_eq_pathInfty_of_not_sameComponent {x y : S}
    (hx_inf : x ≠ pathInfty S hF hsi) (hx_om : x ≠ pathOmega S hF hsi)
    (hx_mid : ∀ htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi, x ≠ pathMiddle S hF hsi htri)
    (hy_inf : y ≠ pathInfty S hF hsi) (hy_om : y ≠ pathOmega S hF hsi)
    (hy_mid : ∀ htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi, y ≠ pathMiddle S hF hsi htri)
    (hnot : ¬ sameComponent S hF hsi x y) : x * y = pathInfty S hF hsi := by
  by_contra hxy_ne; apply hnot
  by_cases htri : ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi
  · have hxy_w : x * y = pathOmega S hF hsi := (mul_eq_pathInfty_or_pathOmega_of_ne_middle hF hsi
      htri (hx_mid htri) (hy_mid htri)).resolve_left hxy_ne
    have hpart z hz1 hz2 hz3 :=
      (((partition_of_triple hF hsi htri z).resolve_left hz1).resolve_left hz2).resolve_left hz3
    rcases hpart x hx_inf hx_om (hx_mid htri) with hxA | hxB | hxC | hxR
    · rcases hpart y hy_inf hy_om (hy_mid htri) with hyA | hyB | hyC | hyR
      · exact (hxy_ne (mem_pathA_mul_mem_pathA_eq_infty hF hsi hxA hyA)).elim
      · exact (hxy_ne (mul_mem_pathB_eq_pathInfty hF hsi x hyB)).elim
      · rcases (mem_pathC_iff hF hsi htri).mp hyC with ⟨b, rfl, _, _⟩
        have hxe : pathEdge S hF hsi htri x b := by rw [pathEdge, mul_assoc]; exact hxy_w
        exact .trans _ b _ (.rel _ _ (.inl ⟨htri, hxe⟩))
          (.symm _ _ (.rel _ _ (.inr (.inr (.inl ⟨htri, x, hxe, rfl⟩)))))
      · exact .rel _ _ (.inr (.inr (.inr ⟨.inr hxA, .inl hyR, hxy_w⟩)))
    · rcases (mem_pathB_iff hF hsi htri).mp hxB with ⟨a, rfl, b, hab⟩
      exact .trans _ a _ (.rel _ _ (.inr (.inl ⟨htri, b, hab, rfl⟩)))
        (.rel _ _ (.inl ⟨htri, hxy_w⟩))
    · exact (hxy_ne (mem_pathC_mul_eq_pathInfty hF hsi hxC y)).elim
    · rcases hpart y hy_inf hy_om (hy_mid htri) with hyA | hyB | hyC | hyR
      exacts [.rel _ _ (.inr (.inr (.inr ⟨.inl hxR, .inr hyA, hxy_w⟩))),
        (hxy_ne (mul_mem_pathB_eq_pathInfty hF hsi x hyB)).elim,
        (hxy_ne (mul_mem_pathC_eq_pathInfty_of_notMem_pathA hF hsi
          ((mem_pathR_iff hF hsi htri).mp hxR).2.2.2.1 hyC)).elim,
        .rel _ _ (.inr (.inr (.inr ⟨.inl hxR, .inl hyR, hxy_w⟩)))]
  · exact .rel x y (.inr (.inr (.inr
      ⟨.inl ((mem_pathR_iff_of_not_triple hF hsi htri).mpr ⟨hx_inf, hx_om⟩),
       .inl ((mem_pathR_iff_of_not_triple hF hsi htri).mpr ⟨hy_inf, hy_om⟩),
       mul_eq_pathOmega_of_not_triple hF hsi htri hxy_ne⟩)))
theorem exists_resEdge_of_not_triple (htri : ¬ ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {x : S} (hx1 : x ≠ pathInfty S hF hsi) (hx2 : x ≠ pathOmega S hF hsi) :
    ∃ y : S, resEdge S hF hsi x y ∨ resEdge S hF hsi y x :=
  let ⟨y, hy⟩ := exists_ne_infty_mul_of_ne hF hsi hx1 hx2
  ⟨y, hy.elim (fun h ↦ .inl (mul_eq_pathOmega_of_not_triple hF hsi htri h))
    (fun h ↦ .inr (mul_eq_pathOmega_of_not_triple hF hsi htri h))⟩
theorem not_triple_component_is_short_path [Finite S]
    (htri : ¬ ∃ a b c : S, a * b * c ≠ pathInfty S hF hsi)
    {x₀ : S} (hx1 : x₀ ≠ pathInfty S hF hsi) (hx2 : x₀ ≠ pathOmega S hF hsi) :
    ∃ (k : ℕ) (p : Fin (k + 1) → S),
      1 ≤ k ∧ k ≤ 2 ∧ Function.Injective p ∧
      Set.range p = {x : S | Relation.EqvGen (resEdge S hF hsi) x₀ x} ∧
      (∀ i : Fin k, resEdge S hF hsi (p i.castSucc) (p i.succ)) ∧
      (∀ x : S, ¬ resEdge S hF hsi x (p 0)) ∧
      (∀ y : S, ¬ resEdge S hF hsi (p ⟨k, Nat.lt_succ_self k⟩) y) :=
  resEdge_component_is_short_path hF hsi x₀
    (fun a ↦ a ≠ pathInfty S hF hsi ∧ a ≠ pathOmega S hF hsi) ⟨hx1, hx2⟩
    (fun _ _ h ↦ by
      have hnw := pathOmega_ne_pathInfty hF hsi
      exact ⟨fun _ ↦ ⟨fun hu ↦ hnw (by rw [resEdge, hu, mul_pathInfty hF hsi] at h; exact h.symm),
          fun hu ↦ hnw (by rw [resEdge, hu, mul_pathOmega hF hsi] at h; exact h.symm)⟩,
        fun _ ↦ ⟨fun hu ↦ hnw (by rw [resEdge, hu, pathInfty_mul hF hsi] at h; exact h.symm),
          fun hu ↦ hnw (by rw [resEdge, hu, pathOmega_mul hF hsi] at h; exact h.symm)⟩⟩)
    (fun _ hx ↦ exists_resEdge_of_not_triple hF hsi htri hx.1 hx.2)
/-- Satisfaction of `Φ_N` in a subdirectly irreducible member of `F` holds iff there is no
sequence `x_0, ..., x_{N+1}` and `y` with `x_i y x_{i+1} = ω` for all `0 ≤ i ≤ N`. -/
theorem satisfies_phiNEq_iff (N : ℕ) :
    SatisfiesEquation S (phiNEq N).2.1 (phiNEq N).2.2 ↔
      ¬ ∃ (x : Fin (N + 2) → S) (y : S),
        ∀ i : Fin (N + 1), x i.castSucc * y * x i.succ = pathOmega S hF hsi := by
  let _ := isFlatSemiring_of_fRel hF hsi; constructor
  · rintro hsat ⟨x, y, hxy⟩
    let v : Fin (N + 4) → S := fun j ↦ if hj : j.1 < N + 2 then x ⟨j.1, hj⟩ else y
    have hv := hsat v; dsimp only [phiNEq] at hv
    simp only [realize_termListSum, realize_powSuccTerm, Term.realize_var, powSucc_succ,
      powSucc_zero, cube_eq_pathInfty hF hsi] at hv
    have hmap t (ht : t ∈ (List.finRange (N + 1)).map (phiNTerm N)) :
        Term.realize v t = pathOmega S hF hsi := by
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      simp only [phiNTerm, realize_mul3Term, Term.realize_var, v]
      split_ifs <;> first | exact hxy i | omega
    have hsum_eq : listSum (((List.finRange (N + 1)).map (phiNTerm N)).map (Term.realize v))
        (by simp) = pathOmega S hF hsi := natLE_antisymm
      (listSum_natLE_of_forall _ fun a ha ↦ by
        rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩; exact (hmap t ht).symm ▸ natLE_refl _)
      (natLE_listSum_of_mem _ (List.mem_map.mpr ⟨_, List.mem_map_of_mem (List.mem_finRange 0),
        hmap _ (List.mem_map_of_mem (List.mem_finRange 0))⟩))
    rw [hsum_eq] at hv; exact pathOmega_ne_pathInfty hF hsi hv
  · intro hno v; dsimp only [phiNEq] at v ⊢
    simp only [realize_termListSum, realize_powSuccTerm, Term.realize_var, powSucc_succ,
      powSucc_zero, cube_eq_pathInfty hF hsi]; by_contra hne
    have hmul (i : Fin (N + 1)) :
        v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ 3)⟩ *
          v ⟨N + 2, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩ *
          v ⟨i.1 + 1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.add_lt_add_right i.isLt 1))⟩ =
          listSum (((List.finRange (N + 1)).map (phiNTerm N)).map (Term.realize v))
            (by simp) := by
      simpa only [phiNTerm, realize_mul3Term, Term.realize_var] using
        eq_of_mem_listSum_ne_flatZero (by simp) hne
          (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange i)))
    have hs_om : listSum (((List.finRange (N + 1)).map (phiNTerm N)).map (Term.realize v))
        (by simp) = pathOmega S hF hsi := by
      rw [← hmul 0] at hne ⊢; exact triple_mul_eq_pathOmega_of_ne_infty hF hsi hne
    exact hno ⟨fun j ↦ v ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ 2)⟩,
      v ⟨N + 2, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩, fun i ↦ (hmul i).trans hs_om⟩
end ComponentTheorems
end PathComponentsDecomposition
end Papers.arxiv_2610_23478
