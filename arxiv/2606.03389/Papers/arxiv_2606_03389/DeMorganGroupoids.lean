module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Spectral duality for some
   modal and residuated groupoid expansions of De Morgan algebras", arXiv:2606.03389 (v1),
   https://arxiv.org/abs/2606.03389v1.
   Original paper copyright (c) 2026 Joseph McDonald, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_03389.S4DeMorganDuality

import PaperLib.Logic.NonClassical.ModalAlgebra

/-!
# De Morgan Groupoids, Filter Fusion, DMGrp-Spaces, and Representation

Formalizes Sections 4.1–4.3 of Joseph McDonald, *Spectral duality for some modal and residuated
groupoid expansions of De Morgan algebras* (`arXiv:2606.03389v1`):

- **De Morgan groupoids (`DeMorganGroupoid`)**: De Morgan algebras equipped with a binary fusion
  operation $\cdot$, a left-residual implication $\to$, and a left identity $t$ satisfying
  $t \cdot a = a$, $a \cdot 0 = 0 \cdot a = 0$, distributivity of $\cdot$ over binary joins in both
  arguments, and left residuation $a \cdot b \le c \iff a \le b \to c$ (Definition 4.1).
- **Filter fusion (`DeMorganGroupoid.filterFusion`) and Urquhart's prime-lifting lemma**:
  $x \odot y = \{c \in A \mid \exists a \in x,\, \exists b \in y,\, a \cdot b \le c\}$ is a filter
  whenever $x, y$ are filters (Lemma 4.4(1)), and if $x \odot y \subseteq z$ for a prime filter $z$,
  there exist prime filters $x' \supseteq x$ and $y' \supseteq y$ with $x' \odot y' \subseteq z$
  (Lemma 4.4(2), proved via Zorn's lemma).
- **DMGrp-spaces (`DMGrpSpectralSpace`)**: De Morgan spectral spaces equipped with a ternary
  relation $S \subseteq X^3$ and a compact open unit subset $\Theta \in \Omega(X)$ satisfying
  closure of $\Omega(X)$ under $U \circ V$ and $U \to V$, specialization monotonicity of $S$,
  separation for $\neg Sxyz$, and $y \leqslant z \iff \exists x \in \Theta,\, Sxyz$
  (Definition 4.5).
- **Prime spectrum $\mathcal{F}_0(A)$ and dual algebra $\mathcal{G}_0(X)$**:
  `PrimeFilterSpectrum.instDMGrpSpectralSpace` (Lemma 4.7) and
  `TopologicalSpace.CompactOpens.instDeMorganGroupoid` (Lemma 4.8).
- **Representation and algebraic realization**: `DeMorganGroupoid.repEquiv` (Theorem 4.9),
  `DMGrpSpectralSpace.evalHomeomorph` (Theorem 4.10), topological filter fusion and Corollary 4.12,
  relational isomorphism `DMGrpSpectralSpace.evalPrimeFilter_ternaryRel_iff` (Theorem 4.13), and
  unit preservation `DMGrpSpectralSpace.image_evalPrimeFilter_unitSet` (Theorem 4.14).

## Main declarations

- `DeMorganGroupoid`, `DeMorganGroupoidHom`, `DeMorganGroupoidEquiv`.
- `DeMorganGroupoid.filterFusion`, `DeMorganGroupoid.exists_isPrime_left_of_filterFusion_le`,
  `DeMorganGroupoid.exists_isPrime_right_of_filterFusion_le`,
  `DeMorganGroupoid.exists_isPrime_filterFusion_le`.
- `TernaryFrame.fusionOp`, `TernaryFrame.impOp`, `DMGrpSpectralSpace`.
- `PrimeFilterSpectrum.unitSet`, `PrimeFilterSpectrum.ternaryRel`,
  `PrimeFilterSpectrum.instDMGrpSpectralSpace`,
  `TopologicalSpace.CompactOpens.instDeMorganGroupoid`.
- `DeMorganGroupoid.repEquiv`, `DMGrpSpectralSpace.evalHomeomorph`,
  `DMGrpSpectralSpace.compactOpenFilterFusion`,
  `DMGrpSpectralSpace.exists_isPrime_compactOpenFilterFusion_le`,
  `DMGrpSpectralSpace.evalPrimeFilter_ternaryRel_iff`,
  `DMGrpSpectralSpace.image_evalPrimeFilter_unitSet`.

## Source correspondence

From `main.tex` (Sections 4.1–4.3, `arXiv:2606.03389v1`):

- Definition 4.1 & Remark 4.2 (`\label{dem groupoid}`, lines 566–581): `DeMorganGroupoid`.
- Definition 4.3 (`\label{definition 4.3}`, lines 582–585): `DeMorganGroupoid.filterFusion`.
- Lemma 4.4 (`\label{lemma 4.3}`, lines 586–595): `DeMorganGroupoid.filterFusion`,
  `DeMorganGroupoid.exists_isPrime_filterFusion_le`.
- Definition 4.5 (`\label{demg space}`, lines 600–615): `TernaryFrame.fusionOp`,
  `TernaryFrame.impOp`, `DMGrpSpectralSpace`.
- Definition 4.6 (`\label{prime spectrum1}`, lines 618–628): `PrimeFilterSpectrum.unitSet`,
  `PrimeFilterSpectrum.ternaryRel`.
- Lemma 4.7 (`\label{lemma 4.7}`, lines 629–641): `PrimeFilterSpectrum.instDMGrpSpectralSpace`.
- Lemma 4.8 (`\label{lemma 4.8}`, lines 642–652):
  `TopologicalSpace.CompactOpens.instDeMorganGroupoid`.
- Theorem 4.9 (lines 654–660): `DeMorganGroupoid.repEquiv`.
- Theorem 4.10 (lines 662–667): `DMGrpSpectralSpace.evalHomeomorph`.
- Definition 4.11 & Corollary 4.12 (lines 669–682):
  `DMGrpSpectralSpace.compactOpenFilterFusion`,
  `DMGrpSpectralSpace.exists_isPrime_compactOpenFilterFusion_le`.
- Theorem 4.13 (lines 683–690): `DMGrpSpectralSpace.evalPrimeFilter_ternaryRel_iff`.
- Theorem 4.14 (`\label{algebraic realization 2}`, lines 692–698):
  `DMGrpSpectralSpace.image_evalPrimeFilter_unitSet`.
-/

@[expose] public section

open InvolutionLattice TopologicalSpace Topology

namespace Papers.arxiv_2606_03389

/-! ### De Morgan groupoids -/

/-- A *De Morgan groupoid* is a De Morgan algebra `A` equipped with a binary fusion operation
`fusion` ($\cdot$), a residual implication `imp` ($\to$), and a left identity `unit` ($t$)
satisfying:
1. $t \cdot a = a$,
2. $a \cdot \bot = \bot$ and $\bot \cdot a = \bot$,
3. $a \cdot (b \vee c) = (a \cdot b) \vee (a \cdot c)$ and $(a \vee b) \cdot c = (a \cdot c) \vee
   (b \cdot c)$,
4. $a \cdot b \le c \iff a \le b \to c$. -/
class DeMorganGroupoid (A : Type*) extends DeMorganAlgebra A where
  /-- Binary fusion operation $\cdot : A \times A \to A$. -/
  fusion : A → A → A
  /-- Left-residual implication $\to : A \times A \to A$. -/
  imp : A → A → A
  /-- Left identity constant $t \in A$. -/
  unit : A
  /-- Left groupoid identity: $t \cdot a = a$. -/
  unit_fusion (a : A) : fusion unit a = a
  /-- Right absorption of $\bot$: $a \cdot 0 = 0$. -/
  fusion_bot (a : A) : fusion a ⊥ = ⊥
  /-- Left absorption of $\bot$: $0 \cdot a = 0$. -/
  bot_fusion (a : A) : fusion ⊥ a = ⊥
  /-- Right distributivity of $\cdot$ over $\vee$: $a \cdot (b \vee c) = (a \cdot b) \vee
  (a \cdot c)$. -/
  fusion_sup (a b c : A) : fusion a (b ⊔ c) = fusion a b ⊔ fusion a c
  /-- Left distributivity of $\cdot$ over $\vee$: $(a \vee b) \cdot c = (a \cdot c) \vee
  (b \cdot c)$. -/
  sup_fusion (a b c : A) : fusion (a ⊔ b) c = fusion a c ⊔ fusion b c
  /-- Left residuation law: $a \cdot b \le c \iff a \le b \to c$. -/
  fusion_le_iff_le_imp {a b c : A} : fusion a b ≤ c ↔ a ≤ imp b c

namespace DeMorganGroupoid

variable {A : Type*} [DeMorganGroupoid A]

attribute [local simp, local grind =] unit_fusion fusion_bot bot_fusion fusion_sup sup_fusion

/-- Monotonicity of `fusion` in the first argument. -/
theorem fusion_mono_left {a₁ a₂ : A} (h : a₁ ≤ a₂) (b : A) : fusion a₁ b ≤ fusion a₂ b := by
  have heq : fusion a₂ b = fusion a₁ b ⊔ fusion a₂ b := by
    rw [← sup_fusion, sup_eq_right.mpr h]
  exact le_sup_left.trans_eq heq.symm

/-- Monotonicity of `fusion` in the second argument. -/
theorem fusion_mono_right (a : A) {b₁ b₂ : A} (h : b₁ ≤ b₂) : fusion a b₁ ≤ fusion a b₂ := by
  have heq : fusion a b₂ = fusion a b₁ ⊔ fusion a b₂ := by
    rw [← fusion_sup, sup_eq_right.mpr h]
  exact le_sup_left.trans_eq heq.symm

/-- Joint monotonicity of `fusion`. -/
theorem fusion_mono {a₁ a₂ b₁ b₂ : A} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    fusion a₁ b₁ ≤ fusion a₂ b₂ :=
  (fusion_mono_left ha b₁).trans (fusion_mono_right a₂ hb)

/-- Modus ponens law `(b → c) · b ≤ c` in a De Morgan groupoid. -/
theorem imp_fusion_le (b c : A) : fusion (imp b c) b ≤ c :=
  fusion_le_iff_le_imp.mpr le_rfl

/-! ### Filter fusion $x \odot y$ and prime-filter lifting -/

/-- For filters `x, y : Order.PFilter A` on a De Morgan groupoid `A`, their fusion
$x \odot y = \{c \in A \mid \exists a \in x,\, \exists b \in y,\, a \cdot b \le c\}$ is a filter
on `A`. -/
def filterFusion (x y : Order.PFilter A) : Order.PFilter A :=
  (Order.IsPFilter.of_def (F := {c : A | ∃ a ∈ x, ∃ b ∈ y, fusion a b ≤ c})
    ⟨⊤, ⊤, x.top_mem, ⊤, y.top_mem, le_top⟩
    (fun c₁ ⟨a₁, ha₁, b₁, hb₁, hc₁⟩ c₂ ⟨a₂, ha₂, b₂, hb₂, hc₂⟩ ↦
      ⟨c₁ ⊓ c₂,
        ⟨a₁ ⊓ a₂, x.inf_mem ha₁ ha₂, b₁ ⊓ b₂, y.inf_mem hb₁ hb₂,
          le_inf ((fusion_mono inf_le_left inf_le_left).trans hc₁)
            ((fusion_mono inf_le_right inf_le_right).trans hc₂)⟩,
        inf_le_left, inf_le_right⟩)
    (fun h₁₂ ⟨a, ha, b, hb, hc⟩ ↦ ⟨a, ha, b, hb, hc.trans h₁₂⟩)).toPFilter

/-- Membership characterization of `DeMorganGroupoid.filterFusion`. -/
@[simp, grind =]
lemma mem_filterFusion_iff {x y : Order.PFilter A} {c : A} :
    c ∈ filterFusion x y ↔ ∃ a ∈ x, ∃ b ∈ y, fusion a b ≤ c := Iff.rfl

/-- Monotonicity of `DeMorganGroupoid.filterFusion` in both arguments. -/
theorem filterFusion_mono {x₁ x₂ y₁ y₂ : Order.PFilter A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    filterFusion x₁ y₁ ≤ filterFusion x₂ y₂ :=
  fun _ ⟨a, ha, b, hb, h⟩ ↦ ⟨a, hx ha, b, hy hb, h⟩

/-- Given filters `x, y` and a prime filter `z` on a De Morgan groupoid `A` with `x ⊙ y ≤ z`, there
exists a prime filter `x' ≥ x` satisfying `x' ⊙ y ≤ z`. -/
theorem exists_isPrime_left_of_filterFusion_le {x y z : Order.PFilter A} (hz : z.IsPrime)
    (hxyz : filterFusion x y ≤ z) :
    ∃ x' : Order.PFilter A, x'.IsPrime ∧ x ≤ x' ∧ filterFusion x' y ≤ z := by
  let 𝒞 : Set (Order.PFilter A) := {F | x ≤ F ∧ filterFusion F y ≤ z}
  have hx𝒞 : x ∈ 𝒞 := ⟨le_rfl, hxyz⟩
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ≤ ·) c → ∀ F₀ ∈ c, ∃ ub ∈ 𝒞, ∀ F ∈ c, F ≤ ub := by
    intro c hc hch F₀ hF₀
    let Uset : Set A := ⋃ F ∈ c, (F : Set A)
    have hU : Order.IsPFilter Uset := by
      refine Order.IsPFilter.of_def ?_ ?_ ?_
      · exact ⟨⊤, Set.mem_biUnion hF₀ F₀.top_mem⟩
      · intro a ha b hb
        obtain ⟨Fa, hFa, haF⟩ := Set.mem_iUnion₂.mp ha
        obtain ⟨Fb, hFb, hbF⟩ := Set.mem_iUnion₂.mp hb
        rcases hch.total hFa hFb with hle | hle
        · exact ⟨a ⊓ b, Set.mem_biUnion hFb (Fb.inf_mem (hle haF) hbF), inf_le_left, inf_le_right⟩
        · exact ⟨a ⊓ b, Set.mem_biUnion hFa (Fa.inf_mem haF (hle hbF)), inf_le_left, inf_le_right⟩
      · intro a b hab ha
        obtain ⟨Fa, hFa, haF⟩ := Set.mem_iUnion₂.mp ha
        exact Set.mem_biUnion hFa (Fa.mem_of_le hab haF)
    refine ⟨hU.toPFilter, ⟨?_, ?_⟩, fun F hF a ha ↦ Set.mem_biUnion hF ha⟩
    · exact fun a ha ↦ Set.mem_biUnion hF₀ ((hc hF₀).1 ha)
    · rintro d ⟨a, ha, b, hb, hab⟩
      obtain ⟨Fa, hFa, haF⟩ := Set.mem_iUnion₂.mp ha
      exact (hc hFa).2 ⟨a, haF, b, hb, hab⟩
  obtain ⟨P, hxP, hPmax⟩ := zorn_le_nonempty₀ 𝒞 hchain x hx𝒞
  have hPyz : filterFusion P y ≤ z := hPmax.prop.2
  have hPbot : (⊥ : A) ∉ P := fun hbot ↦ by
    have hbotz : (⊥ : A) ∈ z := hPyz ⟨⊥, hbot, ⊤, y.top_mem, by simp⟩
    exact Order.PFilter.isProper_iff_bot_notMem.mp hz.isProper hbotz
  have hPprime : P.IsPrime := by
    refine ⟨⟨?_, ⟨⊥, hPbot⟩, ?_⟩⟩
    · intro a b hab hb ha
      exact hb (P.mem_of_le hab ha)
    · intro a ha b hb
      refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
      intro hab
      have hext : ∀ u : A, u ∉ P → ∃ p ∈ P, ∃ q ∈ y, fusion (p ⊓ u) q ∉ z := by
        intro u hu
        let Fu : Order.PFilter A :=
          (Order.IsPFilter.of_def (F := {w : A | ∃ p ∈ P, p ⊓ u ≤ w})
            ⟨⊤, ⊤, P.top_mem, le_top⟩
            (fun w₁ ⟨p₁, hp₁, hw₁⟩ w₂ ⟨p₂, hp₂, hw₂⟩ ↦
              ⟨w₁ ⊓ w₂, ⟨p₁ ⊓ p₂, P.inf_mem hp₁ hp₂,
                le_inf ((inf_le_inf_right u inf_le_left).trans hw₁)
                  ((inf_le_inf_right u inf_le_right).trans hw₂)⟩, inf_le_left, inf_le_right⟩)
            (fun h₁₂ ⟨p, hp, hw⟩ ↦ ⟨p, hp, hw.trans h₁₂⟩)).toPFilter
        have hP_le_Fu : P ≤ Fu := fun p hp ↦ ⟨p, hp, inf_le_left⟩
        have hu_Fu : u ∈ Fu := ⟨⊤, P.top_mem, by simp⟩
        have hFu_not : Fu ∉ 𝒞 := fun hFu𝒞 ↦ hu (hPmax.le_of_ge hFu𝒞 hP_le_Fu hu_Fu)
        have hnotle : ¬ filterFusion Fu y ≤ z := fun hle ↦ hFu_not ⟨hxP.trans hP_le_Fu, hle⟩
        rw [IsConcreteLE.le_iff] at hnotle
        push Not at hnotle
        obtain ⟨d, ⟨w, ⟨p, hp, hpuw⟩, q, hq, hwqd⟩, hdz⟩ := hnotle
        exact ⟨p, hp, q, hq, fun hmem ↦
          hdz (z.mem_of_le ((fusion_mono_left hpuw q).trans hwqd) hmem)⟩
      obtain ⟨p₁, hp₁, q₁, hq₁, hnot₁⟩ := hext a ha
      obtain ⟨p₂, hp₂, q₂, hq₂, hnot₂⟩ := hext b hb
      let p := p₁ ⊓ p₂
      let q := q₁ ⊓ q₂
      have hpP : p ∈ P := P.inf_mem hp₁ hp₂
      have hqy : q ∈ y := y.inf_mem hq₁ hq₂
      have hmemz : fusion (p ⊓ (a ⊔ b)) q ∈ z :=
        hPyz ⟨p ⊓ (a ⊔ b), P.inf_mem hpP hab, q, hqy, le_rfl⟩
      rw [inf_sup_left, sup_fusion] at hmemz
      have hdisj : fusion (p ⊓ a) q ∈ z ∨ fusion (p ⊓ b) q ∈ z := by
        by_contra! hboth
        exact (hz.compl_ideal.toIdeal.sup_mem hboth.1 hboth.2) hmemz
      rcases hdisj with h1 | h2
      · exact hnot₁ (z.mem_of_le (fusion_mono (inf_le_inf_right a inf_le_left) inf_le_left) h1)
      · exact hnot₂ (z.mem_of_le (fusion_mono (inf_le_inf_right b inf_le_right) inf_le_right) h2)
  exact ⟨P, hPprime, hxP, hPyz⟩

/-- Given filters `x, y` and a prime filter `z` on a De Morgan groupoid `A` with `x ⊙ y ≤ z`, there
exists a prime filter `y' ≥ y` satisfying `x ⊙ y' ≤ z`. -/
theorem exists_isPrime_right_of_filterFusion_le {x y z : Order.PFilter A} (hz : z.IsPrime)
    (hxyz : filterFusion x y ≤ z) :
    ∃ y' : Order.PFilter A, y'.IsPrime ∧ y ≤ y' ∧ filterFusion x y' ≤ z := by
  let 𝒞 : Set (Order.PFilter A) := {G | y ≤ G ∧ filterFusion x G ≤ z}
  have hy𝒞 : y ∈ 𝒞 := ⟨le_rfl, hxyz⟩
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ≤ ·) c → ∀ G₀ ∈ c, ∃ ub ∈ 𝒞, ∀ G ∈ c, G ≤ ub := by
    intro c hc hch G₀ hG₀
    let Uset : Set A := ⋃ G ∈ c, (G : Set A)
    have hU : Order.IsPFilter Uset := by
      refine Order.IsPFilter.of_def ?_ ?_ ?_
      · exact ⟨⊤, Set.mem_biUnion hG₀ G₀.top_mem⟩
      · intro a ha b hb
        obtain ⟨Ga, hGa, haG⟩ := Set.mem_iUnion₂.mp ha
        obtain ⟨Gb, hGb, hbG⟩ := Set.mem_iUnion₂.mp hb
        rcases hch.total hGa hGb with hle | hle
        · exact ⟨a ⊓ b, Set.mem_biUnion hGb (Gb.inf_mem (hle haG) hbG), inf_le_left, inf_le_right⟩
        · exact ⟨a ⊓ b, Set.mem_biUnion hGa (Ga.inf_mem haG (hle hbG)), inf_le_left, inf_le_right⟩
      · intro a b hab ha
        obtain ⟨Ga, hGa, haG⟩ := Set.mem_iUnion₂.mp ha
        exact Set.mem_biUnion hGa (Ga.mem_of_le hab haG)
    refine ⟨hU.toPFilter, ⟨?_, ?_⟩, fun G hG a ha ↦ Set.mem_biUnion hG ha⟩
    · exact fun a ha ↦ Set.mem_biUnion hG₀ ((hc hG₀).1 ha)
    · rintro d ⟨a, ha, b, hb, hab⟩
      obtain ⟨Gb, hGb, hbG⟩ := Set.mem_iUnion₂.mp hb
      exact (hc hGb).2 ⟨a, ha, b, hbG, hab⟩
  obtain ⟨Q, hyQ, hQmax⟩ := zorn_le_nonempty₀ 𝒞 hchain y hy𝒞
  have hxQz : filterFusion x Q ≤ z := hQmax.prop.2
  have hQbot : (⊥ : A) ∉ Q := fun hbot ↦ by
    have hbotz : (⊥ : A) ∈ z := hxQz ⟨⊤, x.top_mem, ⊥, hbot, by simp⟩
    exact Order.PFilter.isProper_iff_bot_notMem.mp hz.isProper hbotz
  have hQprime : Q.IsPrime := by
    refine ⟨⟨?_, ⟨⊥, hQbot⟩, ?_⟩⟩
    · intro a b hab hb ha
      exact hb (Q.mem_of_le hab ha)
    · intro a ha b hb
      refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
      intro hab
      have hext : ∀ u : A, u ∉ Q → ∃ p ∈ x, ∃ q ∈ Q, fusion p (q ⊓ u) ∉ z := by
        intro u hu
        let Gu : Order.PFilter A :=
          (Order.IsPFilter.of_def (F := {w : A | ∃ q ∈ Q, q ⊓ u ≤ w})
            ⟨⊤, ⊤, Q.top_mem, le_top⟩
            (fun w₁ ⟨q₁, hq₁, hw₁⟩ w₂ ⟨q₂, hq₂, hw₂⟩ ↦
              ⟨w₁ ⊓ w₂, ⟨q₁ ⊓ q₂, Q.inf_mem hq₁ hq₂,
                le_inf ((inf_le_inf_right u inf_le_left).trans hw₁)
                  ((inf_le_inf_right u inf_le_right).trans hw₂)⟩, inf_le_left, inf_le_right⟩)
            (fun h₁₂ ⟨q, hq, hw⟩ ↦ ⟨q, hq, hw.trans h₁₂⟩)).toPFilter
        have hQ_le_Gu : Q ≤ Gu := fun q hq ↦ ⟨q, hq, inf_le_left⟩
        have hu_Gu : u ∈ Gu := ⟨⊤, Q.top_mem, by simp⟩
        have hGu_not : Gu ∉ 𝒞 := fun hGu𝒞 ↦ hu (hQmax.le_of_ge hGu𝒞 hQ_le_Gu hu_Gu)
        have hnotle : ¬ filterFusion x Gu ≤ z := fun hle ↦ hGu_not ⟨hyQ.trans hQ_le_Gu, hle⟩
        rw [IsConcreteLE.le_iff] at hnotle
        push Not at hnotle
        obtain ⟨d, ⟨p, hp, w, ⟨q, hq, hquw⟩, hpw⟩, hdz⟩ := hnotle
        exact ⟨p, hp, q, hq, fun hmem ↦
          hdz (z.mem_of_le ((fusion_mono_right p hquw).trans hpw) hmem)⟩
      obtain ⟨p₁, hp₁, q₁, hq₁, hnot₁⟩ := hext a ha
      obtain ⟨p₂, hp₂, q₂, hq₂, hnot₂⟩ := hext b hb
      let p := p₁ ⊓ p₂
      let q := q₁ ⊓ q₂
      have hpx : p ∈ x := x.inf_mem hp₁ hp₂
      have hqQ : q ∈ Q := Q.inf_mem hq₁ hq₂
      have hmemz : fusion p (q ⊓ (a ⊔ b)) ∈ z :=
        hxQz ⟨p, hpx, q ⊓ (a ⊔ b), Q.inf_mem hqQ hab, le_rfl⟩
      rw [inf_sup_left, fusion_sup] at hmemz
      have hdisj : fusion p (q ⊓ a) ∈ z ∨ fusion p (q ⊓ b) ∈ z := by
        by_contra! hboth
        exact (hz.compl_ideal.toIdeal.sup_mem hboth.1 hboth.2) hmemz
      rcases hdisj with h1 | h2
      · exact hnot₁ (z.mem_of_le (fusion_mono inf_le_left (inf_le_inf_right a inf_le_left)) h1)
      · exact hnot₂ (z.mem_of_le (fusion_mono inf_le_right (inf_le_inf_right b inf_le_right)) h2)
  exact ⟨Q, hQprime, hyQ, hxQz⟩

/-- Given filters `x, y` and a prime filter `z` on a De Morgan groupoid `A` with `x ⊙ y ≤ z`, there
exist prime filters `x' ≥ x` and `y' ≥ y` such that `x' ⊙ y' ≤ z` (hence also `x' ⊙ y ≤ z` and
`x ⊙ y' ≤ z`). -/
theorem exists_isPrime_filterFusion_le {x y z : Order.PFilter A} (hz : z.IsPrime)
    (hxyz : filterFusion x y ≤ z) :
    ∃ x' y' : Order.PFilter A, x'.IsPrime ∧ y'.IsPrime ∧
      x ≤ x' ∧ y ≤ y' ∧ filterFusion x' y' ≤ z := by
  obtain ⟨x', hx', hxx', hx'yz⟩ := exists_isPrime_left_of_filterFusion_le hz hxyz
  obtain ⟨y', hy', hyy', hx'y'z⟩ := exists_isPrime_right_of_filterFusion_le hz hx'yz
  exact ⟨x', y', hx', hy', hxx', hyy', hx'y'z⟩

end DeMorganGroupoid

/-! ### Ternary frame operators and DMGrp-spaces -/

namespace TernaryFrame

variable {X : Type*}

/-- Binary fusion operator $U \circ V = \{z \in X \mid \exists x \in U,\, \exists y \in V,\, Sxyz\}$
induced by a ternary relation `S : X → X → X → Prop`. -/
def fusionOp (S : X → X → X → Prop) (U V : Set X) : Set X :=
  {z | ∃ x ∈ U, ∃ y ∈ V, S x y z}

/-- Explicit formula for `TernaryFrame.fusionOp`. -/
lemma fusionOp_def (S : X → X → X → Prop) (U V : Set X) :
    fusionOp S U V = {z | ∃ x ∈ U, ∃ y ∈ V, S x y z} := rfl

/-- Membership characterization of `TernaryFrame.fusionOp`. -/
@[simp, grind =]
lemma mem_fusionOp_iff {S : X → X → X → Prop} {U V : Set X} {z : X} :
    z ∈ fusionOp S U V ↔ ∃ x ∈ U, ∃ y ∈ V, S x y z := Iff.rfl

/-- Binary implication operator $U \to V = \{x \in X \mid \forall y, z,\, Sxyz \to y \in U \to
z \in V\}$ induced by a ternary relation `S : X → X → X → Prop`. -/
def impOp (S : X → X → X → Prop) (U V : Set X) : Set X :=
  {x | ∀ ⦃y z : X⦄, S x y z → y ∈ U → z ∈ V}

/-- Explicit formula for `TernaryFrame.impOp`. -/
lemma impOp_def (S : X → X → X → Prop) (U V : Set X) :
    impOp S U V = {x | ∀ ⦃y z : X⦄, S x y z → y ∈ U → z ∈ V} := rfl

/-- Membership characterization of `TernaryFrame.impOp`. -/
@[simp, grind =]
lemma mem_impOp_iff {S : X → X → X → Prop} {U V : Set X} {x : X} :
    x ∈ impOp S U V ↔ ∀ ⦃y z : X⦄, S x y z → y ∈ U → z ∈ V := Iff.rfl

/-- `fusionOp S U ∅ = ∅`. -/
@[simp, grind =]
theorem fusionOp_empty (S : X → X → X → Prop) (U : Set X) : fusionOp S U ∅ = ∅ := by
  ext z; simp

/-- `fusionOp S ∅ U = ∅`. -/
@[simp, grind =]
theorem empty_fusionOp (S : X → X → X → Prop) (U : Set X) : fusionOp S ∅ U = ∅ := by
  ext z; simp

/-- Right distributivity of `fusionOp` over union. -/
@[simp, grind =]
theorem fusionOp_union (S : X → X → X → Prop) (U V W : Set X) :
    fusionOp S U (V ∪ W) = fusionOp S U V ∪ fusionOp S U W := by
  ext z
  simp only [mem_fusionOp_iff, Set.mem_union]
  constructor
  · rintro ⟨x, hx, y, hy | hy, hS⟩
    · exact Or.inl ⟨x, hx, y, hy, hS⟩
    · exact Or.inr ⟨x, hx, y, hy, hS⟩
  · rintro (⟨x, hx, y, hy, hS⟩ | ⟨x, hx, y, hy, hS⟩)
    · exact ⟨x, hx, y, Or.inl hy, hS⟩
    · exact ⟨x, hx, y, Or.inr hy, hS⟩

/-- Left distributivity of `fusionOp` over union. -/
@[simp, grind =]
theorem union_fusionOp (S : X → X → X → Prop) (U V W : Set X) :
    fusionOp S (U ∪ V) W = fusionOp S U W ∪ fusionOp S V W := by
  ext z
  simp only [mem_fusionOp_iff, Set.mem_union]
  constructor
  · rintro ⟨x, hx | hx, y, hy, hS⟩
    · exact Or.inl ⟨x, hx, y, hy, hS⟩
    · exact Or.inr ⟨x, hx, y, hy, hS⟩
  · rintro (⟨x, hx, y, hy, hS⟩ | ⟨x, hx, y, hy, hS⟩)
    · exact ⟨x, Or.inl hx, y, hy, hS⟩
    · exact ⟨x, Or.inr hx, y, hy, hS⟩

/-- Left residuation for `fusionOp` and `impOp`: `U ∘ V ⊆ W ↔ U ⊆ V → W`. -/
theorem fusionOp_subset_iff_subset_impOp (S : X → X → X → Prop) (U V W : Set X) :
    fusionOp S U V ⊆ W ↔ U ⊆ impOp S V W := by
  constructor
  · intro h x hx y z hS hy
    exact h ⟨x, hx, y, hy, hS⟩
  · rintro h z ⟨x, hx, y, hy, hS⟩
    exact h hx hS hy

end TernaryFrame

/-- A *DMGrp-space* is a De Morgan spectral space `X` equipped with a ternary relation
`ternaryRel` ($S$) and a distinguished subset `unitSet` ($\Theta$) satisfying:
1. `fusionOp ternaryRel U V` and `impOp ternaryRel U V` are compact open for $U, V \in \Omega(X)$,
2. monotonicity: $Sxyz \land x' \leqslant x \land y' \leqslant y \land z \leqslant z' \implies
   Sx'y'z'$ (where $u \leqslant v$ is `v ⤳ u`),
3. separation: if $\neg Sxyz$, there exist $U, V \in \Omega(X)$ with $x \in U$, $y \in V$, and
   $z \notin U \circ V$,
4. unit axiom: $\Theta \in \Omega(X)$ and $y \leqslant z \iff \exists x \in \Theta,\, Sxyz$. -/
class DMGrpSpectralSpace (X : Type*) [TopologicalSpace X] extends DeMorganSpectralSpace X where
  /-- Ternary accessibility relation $S \subseteq X^3$. -/
  ternaryRel : X → X → X → Prop
  /-- Distinguished compact open unit subset $\Theta \subseteq X$. -/
  unitSet : Set X
  /-- Compactness of $U \circ V$ for $U, V \in \Omega(X)$. -/
  isCompact_fusionOp {U V : Set X} :
    IsCompact U → IsOpen U → IsCompact V → IsOpen V →
      IsCompact (TernaryFrame.fusionOp ternaryRel U V)
  /-- Openness of $U \circ V$ for $U, V \in \Omega(X)$. -/
  isOpen_fusionOp {U V : Set X} :
    IsCompact U → IsOpen U → IsCompact V → IsOpen V → IsOpen (TernaryFrame.fusionOp ternaryRel U V)
  /-- Compactness of $U \to V$ for $U, V \in \Omega(X)$. -/
  isCompact_impOp {U V : Set X} :
    IsCompact U → IsOpen U → IsCompact V → IsOpen V → IsCompact (TernaryFrame.impOp ternaryRel U V)
  /-- Openness of $U \to V$ for $U, V \in \Omega(X)$. -/
  isOpen_impOp {U V : Set X} :
    IsCompact U → IsOpen U → IsCompact V → IsOpen V → IsOpen (TernaryFrame.impOp ternaryRel U V)
  /-- Monotonicity of $S$ in the specialization order:
  `S x y z` and $x' \leqslant x$ (`x ⤳ x'`), $y' \leqslant y$ (`y ⤳ y'`), $z \leqslant z'$
  (`z' ⤳ z`) imply `S x' y' z'`. -/
  ternaryRel_mono {x x' y y' z z' : X} :
    ternaryRel x y z → x ⤳ x' → y ⤳ y' → z' ⤳ z → ternaryRel x' y' z'
  /-- Relational separation: if $\neg Sxyz$, there exist $U, V \in \Omega(X)$ with $x \in U$,
  $y \in V$, and $z \notin U \circ V$. -/
  exists_compactOpen_sep_of_not_ternaryRel {x y z : X} :
    ¬ ternaryRel x y z →
      ∃ U V : CompactOpens X, x ∈ U ∧ y ∈ V ∧
        z ∉ TernaryFrame.fusionOp ternaryRel (U : Set X) (V : Set X)
  /-- Compactness of $\Theta$. -/
  isCompact_unitSet : IsCompact unitSet
  /-- Openness of $\Theta$. -/
  isOpen_unitSet : IsOpen unitSet
  /-- Unit characterization of the specialization order:
  $y \leqslant z$ (`z ⤳ y`) iff $\exists x \in \Theta,\, Sxyz$. -/
  specializes_iff_exists_unitSet {y z : X} : z ⤳ y ↔ ∃ x ∈ unitSet, ternaryRel x y z

namespace DMGrpSpectralSpace

variable {X : Type*} [TopologicalSpace X] [DMGrpSpectralSpace X]

/-- Bundled compact open `fusionCompactOpen U V` on a `DMGrpSpectralSpace`. -/
def fusionCompactOpen (U V : CompactOpens X) : CompactOpens X :=
  ⟨⟨TernaryFrame.fusionOp ternaryRel (U : Set X) (V : Set X),
    isCompact_fusionOp U.isCompact U.isOpen V.isCompact V.isOpen⟩,
    isOpen_fusionOp U.isCompact U.isOpen V.isCompact V.isOpen⟩

/-- Bundled compact open `impCompactOpen U V` on a `DMGrpSpectralSpace`. -/
def impCompactOpen (U V : CompactOpens X) : CompactOpens X :=
  ⟨⟨TernaryFrame.impOp ternaryRel (U : Set X) (V : Set X),
    isCompact_impOp U.isCompact U.isOpen V.isCompact V.isOpen⟩,
    isOpen_impOp U.isCompact U.isOpen V.isCompact V.isOpen⟩

/-- Bundled compact open `unitCompactOpen` ($\Theta$) on a `DMGrpSpectralSpace`. -/
def unitCompactOpen : CompactOpens X := ⟨⟨unitSet, isCompact_unitSet⟩, isOpen_unitSet⟩

@[simp, grind =] lemma coe_fusionCompactOpen (U V : CompactOpens X) :
    (fusionCompactOpen U V : Set X) =
      TernaryFrame.fusionOp ternaryRel (U : Set X) (V : Set X) := rfl

@[simp, grind =] lemma coe_impCompactOpen (U V : CompactOpens X) :
    (impCompactOpen U V : Set X) = TernaryFrame.impOp ternaryRel (U : Set X) (V : Set X) := rfl

@[simp, grind =] lemma coe_unitCompactOpen : (unitCompactOpen (X := X) : Set X) = unitSet := rfl

end DMGrpSpectralSpace

/-! ### Dual De Morgan groupoid $\mathcal{G}_0(X) = \Omega(X)$ (Lemma 4.8 / `\label{lemma 4.8}`) -/

namespace TopologicalSpace.CompactOpens

/-- For any `DMGrpSpectralSpace X`, the compact open subsets `CompactOpens X` form a
`DeMorganGroupoid`. -/
instance instDeMorganGroupoid {X : Type*} [TopologicalSpace X] [DMGrpSpectralSpace X] :
    DeMorganGroupoid (CompactOpens X) where
  fusion := DMGrpSpectralSpace.fusionCompactOpen
  imp := DMGrpSpectralSpace.impCompactOpen
  unit := DMGrpSpectralSpace.unitCompactOpen
  unit_fusion U := CompactOpens.ext <| by
    ext z
    simp only [DMGrpSpectralSpace.coe_fusionCompactOpen, DMGrpSpectralSpace.coe_unitCompactOpen,
      TernaryFrame.mem_fusionOp_iff]
    constructor
    · rintro ⟨x, hx, y, hyU, hS⟩
      have hspec : z ⤳ y := DMGrpSpectralSpace.specializes_iff_exists_unitSet.mpr ⟨x, hx, hS⟩
      exact hspec.mem_open U.isOpen hyU
    · intro hzU
      obtain ⟨x, hx, hS⟩ :=
        DMGrpSpectralSpace.specializes_iff_exists_unitSet.mp (specializes_refl z)
      exact ⟨x, hx, z, hzU, hS⟩
  fusion_bot U := CompactOpens.ext
    (TernaryFrame.fusionOp_empty DMGrpSpectralSpace.ternaryRel (U : Set X))
  bot_fusion U := CompactOpens.ext
    (TernaryFrame.empty_fusionOp DMGrpSpectralSpace.ternaryRel (U : Set X))
  fusion_sup U V W := CompactOpens.ext
    (TernaryFrame.fusionOp_union DMGrpSpectralSpace.ternaryRel (U : Set X) (V : Set X) (W : Set X))
  sup_fusion U V W := CompactOpens.ext
    (TernaryFrame.union_fusionOp DMGrpSpectralSpace.ternaryRel (U : Set X) (V : Set X) (W : Set X))
  fusion_le_iff_le_imp {U V W} :=
    TernaryFrame.fusionOp_subset_iff_subset_impOp DMGrpSpectralSpace.ternaryRel
      (U : Set X) (V : Set X) (W : Set X)

@[simp, grind =] lemma coe_fusion {X : Type*} [TopologicalSpace X] [DMGrpSpectralSpace X]
    (U V : CompactOpens X) :
    ((DeMorganGroupoid.fusion U V : CompactOpens X) : Set X) =
      TernaryFrame.fusionOp DMGrpSpectralSpace.ternaryRel (U : Set X) (V : Set X) := rfl

@[simp, grind =] lemma coe_imp {X : Type*} [TopologicalSpace X] [DMGrpSpectralSpace X]
    (U V : CompactOpens X) :
    ((DeMorganGroupoid.imp U V : CompactOpens X) : Set X) =
      TernaryFrame.impOp DMGrpSpectralSpace.ternaryRel (U : Set X) (V : Set X) := rfl

@[simp, grind =] lemma coe_unit (X : Type*) [TopologicalSpace X] [DMGrpSpectralSpace X] :
    ((DeMorganGroupoid.unit : CompactOpens X) : Set X) = DMGrpSpectralSpace.unitSet := rfl

end TopologicalSpace.CompactOpens

/-! ### Prime spectrum $\mathcal{F}_0(A)$ of a De Morgan groupoid (Definition 4.6 & Lemma 4.7) -/

namespace PrimeFilterSpectrum

section DeMorganGroupoid

variable {A : Type*} [DeMorganGroupoid A]

/-- Distinguished unit open $\Theta_A = \phi(t) = \{x \in \mathfrak{P}(A) \mid t \in x\}$. -/
def unitSet : Set (PrimeFilterSpectrum A) := phi (DeMorganGroupoid.unit : A)

/-- Definitional unfolding of `PrimeFilterSpectrum.unitSet`. -/
lemma unitSet_def : unitSet (A := A) = phi (DeMorganGroupoid.unit : A) := rfl

/-- Membership characterization of `PrimeFilterSpectrum.unitSet`. -/
@[simp, grind =]
lemma mem_unitSet_iff {x : PrimeFilterSpectrum A} :
    x ∈ unitSet ↔ DeMorganGroupoid.unit ∈ x := Iff.rfl

/-- Canonical ternary relation $S_A xyz \iff x \odot y \subseteq z$ on $\mathfrak{P}(A)$. -/
def ternaryRel (x y z : PrimeFilterSpectrum A) : Prop :=
  DeMorganGroupoid.filterFusion x.toPFilter y.toPFilter ≤ z.toPFilter

/-- Unfolding characterization of `PrimeFilterSpectrum.ternaryRel`. -/
@[grind =]
lemma ternaryRel_iff {x y z : PrimeFilterSpectrum A} :
    ternaryRel x y z ↔ DeMorganGroupoid.filterFusion x.toPFilter y.toPFilter ≤ z.toPFilter :=
  Iff.rfl

/-- Compatibility of `phi` with fusion: $\phi(a) \circ \phi(b) = \phi(a \cdot b)$. -/
@[simp, grind =]
theorem fusionOp_phi (a b : A) :
    TernaryFrame.fusionOp ternaryRel (phi a) (phi b) = phi (DeMorganGroupoid.fusion a b) := by
  ext z
  simp only [TernaryFrame.mem_fusionOp_iff, mem_phi_iff]
  constructor
  · rintro ⟨x, hax, y, hby, hS⟩
    exact hS ⟨a, hax, b, hby, le_rfl⟩
  · intro habz
    have hle :
        DeMorganGroupoid.filterFusion (Order.PFilter.principal a) (Order.PFilter.principal b) ≤
          z.toPFilter := by
      rintro c ⟨u, hu, v, hv, huvc⟩
      exact z.mem_of_le
        ((DeMorganGroupoid.fusion_mono (Order.PFilter.mem_principal.mp hu)
          (Order.PFilter.mem_principal.mp hv)).trans huvc) habz
    obtain ⟨x', y', hx', hy', hax', hby', hS⟩ :=
      DeMorganGroupoid.exists_isPrime_filterFusion_le z.isPrime hle
    exact ⟨⟨x', hx'⟩, hax' (Order.PFilter.mem_principal.mpr le_rfl),
      ⟨y', hy'⟩, hby' (Order.PFilter.mem_principal.mpr le_rfl), hS⟩

/-- Compatibility of `phi` with residual implication: $\phi(a) \to \phi(b) = \phi(a \to b)$. -/
@[simp, grind =]
theorem impOp_phi (a b : A) :
    TernaryFrame.impOp ternaryRel (phi a) (phi b) = phi (DeMorganGroupoid.imp a b) := by
  ext x
  simp only [TernaryFrame.mem_impOp_iff, mem_phi_iff]
  constructor
  · intro h
    by_contra hnot
    have hdisj : Disjoint
        (DeMorganGroupoid.filterFusion x.toPFilter (Order.PFilter.principal a) : Set A)
        (Order.Ideal.principal b : Set A) := by
      rw [Set.disjoint_left]
      rintro c ⟨u, hux, v, hva, huvc⟩ hcb
      have hle : DeMorganGroupoid.fusion u a ≤ b :=
        (DeMorganGroupoid.fusion_mono_right u (Order.PFilter.mem_principal.mp hva)).trans
          (huvc.trans (Order.Ideal.mem_principal.mp hcb))
      exact hnot (x.mem_of_le (DeMorganGroupoid.fusion_le_iff_le_imp.mp hle) hux)
    obtain ⟨z', hz', hxz', hzb⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    obtain ⟨y', hy', hay', hS⟩ :=
      DeMorganGroupoid.exists_isPrime_right_of_filterFusion_le hz' hxz'
    have hbz' : b ∈ (⟨z', hz'⟩ : PrimeFilterSpectrum A) :=
      h (y := ⟨y', hy'⟩) (z := ⟨z', hz'⟩) hS (hay' (Order.PFilter.mem_principal.mpr le_rfl))
    exact Set.disjoint_left.mp hzb hbz' Order.Ideal.mem_principal_self
  · intro habx y z hS hay
    exact hS ⟨DeMorganGroupoid.imp a b, habx, a, hay, DeMorganGroupoid.imp_fusion_le a b⟩

/-- For any `DeMorganGroupoid A`, `PrimeFilterSpectrum A` with `invMap`, `ternaryRel`, and
`unitSet` is a `DMGrpSpectralSpace`. -/
instance instDMGrpSpectralSpace : DMGrpSpectralSpace (PrimeFilterSpectrum A) where
  ternaryRel := ternaryRel
  unitSet := unitSet
  isCompact_fusionOp := fun hUc hUo hVc hVo ↦ by
    obtain ⟨a, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hUc hUo
    obtain ⟨b, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hVc hVo
    rw [fusionOp_phi]
    exact isCompact_phi (DeMorganGroupoid.fusion a b)
  isOpen_fusionOp := fun hUc hUo hVc hVo ↦ by
    obtain ⟨a, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hUc hUo
    obtain ⟨b, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hVc hVo
    rw [fusionOp_phi]
    exact isOpen_phi (DeMorganGroupoid.fusion a b)
  isCompact_impOp := fun hUc hUo hVc hVo ↦ by
    obtain ⟨a, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hUc hUo
    obtain ⟨b, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hVc hVo
    rw [impOp_phi]
    exact isCompact_phi (DeMorganGroupoid.imp a b)
  isOpen_impOp := fun hUc hUo hVc hVo ↦ by
    obtain ⟨a, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hUc hUo
    obtain ⟨b, rfl⟩ := exists_phi_eq_of_isCompact_isOpen hVc hVo
    rw [impOp_phi]
    exact isOpen_phi (DeMorganGroupoid.imp a b)
  ternaryRel_mono := fun hS hx hy hz ↦
    (DeMorganGroupoid.filterFusion_mono (specializes_iff_le.mp hx)
      (specializes_iff_le.mp hy)).trans (hS.trans (specializes_iff_le.mp hz))
  exists_compactOpen_sep_of_not_ternaryRel := fun {x y z} hnot ↦ by
    simp only [ternaryRel_iff, IsConcreteLE.le_iff, DeMorganGroupoid.mem_filterFusion_iff,
      not_forall] at hnot
    obtain ⟨c, ⟨a, hax, b, hby, habc⟩, hcz⟩ := hnot
    refine ⟨phiCompactOpen a, phiCompactOpen b, hax, hby, ?_⟩
    rw [coe_phiCompactOpen, coe_phiCompactOpen, fusionOp_phi]
    exact fun habz ↦ hcz (z.mem_of_le habc habz)
  isCompact_unitSet := isCompact_phi DeMorganGroupoid.unit
  isOpen_unitSet := isOpen_phi DeMorganGroupoid.unit
  specializes_iff_exists_unitSet := fun {y z} ↦ by
    rw [specializes_iff_le]
    constructor
    · intro hyz
      have hle : DeMorganGroupoid.filterFusion (Order.PFilter.principal DeMorganGroupoid.unit)
          y.toPFilter ≤ z.toPFilter := by
        rintro c ⟨u, hu, b, hby, hubc⟩
        have hbc : b ≤ c := by
          calc
            b = DeMorganGroupoid.fusion DeMorganGroupoid.unit b :=
              (DeMorganGroupoid.unit_fusion b).symm
            _ ≤ DeMorganGroupoid.fusion u b :=
              DeMorganGroupoid.fusion_mono_left (Order.PFilter.mem_principal.mp hu) b
            _ ≤ c := hubc
        exact z.mem_of_le hbc (hyz hby)
      obtain ⟨x', hx', htx', hS⟩ :=
        DeMorganGroupoid.exists_isPrime_left_of_filterFusion_le z.isPrime hle
      exact ⟨⟨x', hx'⟩, htx' (Order.PFilter.mem_principal.mpr le_rfl), hS⟩
    · rintro ⟨x, htx, hS⟩ b hby
      exact hS ⟨DeMorganGroupoid.unit, htx, b, hby, (DeMorganGroupoid.unit_fusion b).le⟩

end DeMorganGroupoid

end PrimeFilterSpectrum

/-! ### Homomorphisms, isomorphisms, representation, and algebraic realization (Theorems 4.9–4.14)
-/

/-- A homomorphism of De Morgan groupoids preserves $\wedge, \vee, -, \cdot, \to, t, 0, 1$. -/
structure DeMorganGroupoidHom (A B : Type*) [DeMorganGroupoid A] [DeMorganGroupoid B] extends
    DeMorganHom A B where
  /-- Preservation of fusion $\cdot$. -/
  map_fusion' (a b : A) :
    toFun (DeMorganGroupoid.fusion a b) = DeMorganGroupoid.fusion (toFun a) (toFun b)
  /-- Preservation of residual implication $\to$. -/
  map_imp' (a b : A) :
    toFun (DeMorganGroupoid.imp a b) = DeMorganGroupoid.imp (toFun a) (toFun b)
  /-- Preservation of the left identity constant $t$. -/
  map_unit' : toFun DeMorganGroupoid.unit = DeMorganGroupoid.unit

namespace DeMorganGroupoidHom

variable {A B C : Type*} [DeMorganGroupoid A] [DeMorganGroupoid B] [DeMorganGroupoid C]

/-- `FunLike` instance for `DeMorganGroupoidHom`. -/
instance instFunLike : FunLike (DeMorganGroupoidHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _, _, _⟩ := f
    obtain ⟨g, _, _, _⟩ := g
    have : f = g := DFunLike.coe_injective h
    subst this; rfl

/-- `BoundedLatticeHomClass` instance for `DeMorganGroupoidHom`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (DeMorganGroupoidHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

/-- Extensionality for `DeMorganGroupoidHom`. -/
@[ext]
theorem ext {f g : DeMorganGroupoidHom A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Preservation of the De Morgan involution by a `DeMorganGroupoidHom`. -/
@[simp, grind =] theorem map_inv (f : DeMorganGroupoidHom A B) (a : A) :
    f (inv a) = inv (f a) := f.toDeMorganHom.map_inv a

/-- Preservation of fusion by a `DeMorganGroupoidHom`. -/
@[simp, grind =] theorem map_fusion (f : DeMorganGroupoidHom A B) (a b : A) :
    f (DeMorganGroupoid.fusion a b) = DeMorganGroupoid.fusion (f a) (f b) := f.map_fusion' a b

/-- Preservation of residual implication by a `DeMorganGroupoidHom`. -/
@[simp, grind =] theorem map_imp (f : DeMorganGroupoidHom A B) (a b : A) :
    f (DeMorganGroupoid.imp a b) = DeMorganGroupoid.imp (f a) (f b) := f.map_imp' a b

/-- Preservation of the left identity constant by a `DeMorganGroupoidHom`. -/
@[simp, grind =] theorem map_unit (f : DeMorganGroupoidHom A B) :
    f DeMorganGroupoid.unit = DeMorganGroupoid.unit := f.map_unit'

variable (A) in
/-- Identity `DeMorganGroupoidHom`. -/
protected def id : DeMorganGroupoidHom A A where
  toDeMorganHom := DeMorganHom.id A
  map_fusion' _ _ := rfl
  map_imp' _ _ := rfl
  map_unit' := rfl

@[simp, grind =] lemma id_apply (a : A) : DeMorganGroupoidHom.id A a = a := rfl

/-- Composition of `DeMorganGroupoidHom`s. -/
def comp (g : DeMorganGroupoidHom B C) (f : DeMorganGroupoidHom A B) :
    DeMorganGroupoidHom A C where
  toDeMorganHom := g.toDeMorganHom.comp f.toDeMorganHom
  map_fusion' a b := by
    change g (f (DeMorganGroupoid.fusion a b)) = DeMorganGroupoid.fusion (g (f a)) (g (f b))
    rw [f.map_fusion, g.map_fusion]
  map_imp' a b := by
    change g (f (DeMorganGroupoid.imp a b)) = DeMorganGroupoid.imp (g (f a)) (g (f b))
    rw [f.map_imp, g.map_imp]
  map_unit' := by
    change g (f DeMorganGroupoid.unit) = DeMorganGroupoid.unit
    rw [f.map_unit, g.map_unit]

@[simp, grind =] lemma comp_apply (g : DeMorganGroupoidHom B C) (f : DeMorganGroupoidHom A B)
    (a : A) : g.comp f a = g (f a) := rfl
@[simp] lemma id_comp (f : DeMorganGroupoidHom A B) : (DeMorganGroupoidHom.id B).comp f = f := rfl
@[simp] lemma comp_id (f : DeMorganGroupoidHom A B) : f.comp (DeMorganGroupoidHom.id A) = f := rfl
@[simp] lemma comp_assoc {D : Type*} [DeMorganGroupoid D] (h : DeMorganGroupoidHom C D)
    (g : DeMorganGroupoidHom B C) (f : DeMorganGroupoidHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end DeMorganGroupoidHom

/-- An isomorphism of De Morgan groupoids. -/
structure DeMorganGroupoidEquiv (A B : Type*) [DeMorganGroupoid A] [DeMorganGroupoid B] extends
    DeMorganEquiv A B where
  /-- Preservation of fusion $\cdot$. -/
  map_fusion' (a b : A) :
    toFun (DeMorganGroupoid.fusion a b) = DeMorganGroupoid.fusion (toFun a) (toFun b)
  /-- Preservation of residual implication $\to$. -/
  map_imp' (a b : A) :
    toFun (DeMorganGroupoid.imp a b) = DeMorganGroupoid.imp (toFun a) (toFun b)
  /-- Preservation of the left identity constant $t$. -/
  map_unit' : toFun DeMorganGroupoid.unit = DeMorganGroupoid.unit

namespace DeMorganGroupoidEquiv

variable {A B : Type*} [DeMorganGroupoid A] [DeMorganGroupoid B]

/-- `EquivLike` instance for `DeMorganGroupoidEquiv`. -/
instance instEquivLike : EquivLike (DeMorganGroupoidEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨e₁, _, _, _⟩ := e₁
    obtain ⟨e₂, _, _, _⟩ := e₂
    have : e₁ = e₂ := DFunLike.coe_injective h₁
    subst this; rfl

/-- `OrderIsoClass` instance for `DeMorganGroupoidEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (DeMorganGroupoidEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- Preservation of the De Morgan involution by a `DeMorganGroupoidEquiv`. -/
@[simp, grind =] theorem map_inv (e : DeMorganGroupoidEquiv A B) (a : A) :
    e (inv a) = inv (e a) := e.toDeMorganEquiv.map_inv a

/-- Preservation of fusion by a `DeMorganGroupoidEquiv`. -/
@[simp, grind =] theorem map_fusion (e : DeMorganGroupoidEquiv A B) (a b : A) :
    e (DeMorganGroupoid.fusion a b) = DeMorganGroupoid.fusion (e a) (e b) := e.map_fusion' a b

/-- Preservation of residual implication by a `DeMorganGroupoidEquiv`. -/
@[simp, grind =] theorem map_imp (e : DeMorganGroupoidEquiv A B) (a b : A) :
    e (DeMorganGroupoid.imp a b) = DeMorganGroupoid.imp (e a) (e b) := e.map_imp' a b

/-- Preservation of the left identity constant by a `DeMorganGroupoidEquiv`. -/
@[simp, grind =] theorem map_unit (e : DeMorganGroupoidEquiv A B) :
    e DeMorganGroupoid.unit = DeMorganGroupoid.unit := e.map_unit'

/-- View a `DeMorganGroupoidEquiv` as a `DeMorganGroupoidHom`. -/
def toDeMorganGroupoidHom (e : DeMorganGroupoidEquiv A B) : DeMorganGroupoidHom A B where
  toDeMorganHom := e.toDeMorganEquiv.toDeMorganHom
  map_fusion' := e.map_fusion
  map_imp' := e.map_imp
  map_unit' := e.map_unit

@[simp, grind =] lemma toDeMorganGroupoidHom_apply (e : DeMorganGroupoidEquiv A B) (a : A) :
    e.toDeMorganGroupoidHom a = e a := rfl

/-- Inverse of a `DeMorganGroupoidEquiv`. -/
protected def symm (e : DeMorganGroupoidEquiv A B) : DeMorganGroupoidEquiv B A where
  toDeMorganEquiv := DeMorganEquiv.symm e.toDeMorganEquiv
  map_fusion' a b := e.toRelIso.injective <| by
    change e.toRelIso (e.toRelIso.symm (DeMorganGroupoid.fusion a b)) =
      e.toRelIso (DeMorganGroupoid.fusion (e.toRelIso.symm a) (e.toRelIso.symm b))
    rw [e.toRelIso.apply_symm_apply,
      show e.toRelIso (DeMorganGroupoid.fusion (e.toRelIso.symm a) (e.toRelIso.symm b)) =
        DeMorganGroupoid.fusion (e.toRelIso (e.toRelIso.symm a))
          (e.toRelIso (e.toRelIso.symm b)) from e.map_fusion _ _,
      e.toRelIso.apply_symm_apply, e.toRelIso.apply_symm_apply]
  map_imp' a b := e.toRelIso.injective <| by
    change e.toRelIso (e.toRelIso.symm (DeMorganGroupoid.imp a b)) =
      e.toRelIso (DeMorganGroupoid.imp (e.toRelIso.symm a) (e.toRelIso.symm b))
    rw [e.toRelIso.apply_symm_apply,
      show e.toRelIso (DeMorganGroupoid.imp (e.toRelIso.symm a) (e.toRelIso.symm b)) =
        DeMorganGroupoid.imp (e.toRelIso (e.toRelIso.symm a))
          (e.toRelIso (e.toRelIso.symm b)) from e.map_imp _ _,
      e.toRelIso.apply_symm_apply, e.toRelIso.apply_symm_apply]
  map_unit' := e.toRelIso.injective <| by
    change e.toRelIso (e.toRelIso.symm DeMorganGroupoid.unit) = e.toRelIso DeMorganGroupoid.unit
    rw [e.toRelIso.apply_symm_apply,
      show e.toRelIso DeMorganGroupoid.unit = DeMorganGroupoid.unit from e.map_unit]

@[simp, grind =] lemma symm_apply_apply (e : DeMorganGroupoidEquiv A B) (a : A) :
    e.symm (e a) = a := e.toDeMorganEquiv.symm_apply_apply a

@[simp, grind =] lemma apply_symm_apply (e : DeMorganGroupoidEquiv A B) (b : B) :
    e (e.symm b) = b := e.toDeMorganEquiv.apply_symm_apply b

end DeMorganGroupoidEquiv

namespace DeMorganGroupoid

/-- Every De Morgan groupoid `A` is isomorphic to $\mathcal{G}_0(\mathcal{F}_0(A)) =
\Omega(\mathfrak{P}(A))$. -/
noncomputable def repEquiv (A : Type*) [DeMorganGroupoid A] :
    DeMorganGroupoidEquiv A (CompactOpens (PrimeFilterSpectrum A)) where
  toDeMorganEquiv := DeMorganAlgebra.repEquiv A
  map_fusion' a b := CompactOpens.ext (PrimeFilterSpectrum.fusionOp_phi a b).symm
  map_imp' a b := CompactOpens.ext (PrimeFilterSpectrum.impOp_phi a b).symm
  map_unit' := CompactOpens.ext rfl

@[simp, grind =] lemma repEquiv_apply {A : Type*} [DeMorganGroupoid A] (a : A) :
    repEquiv A a = PrimeFilterSpectrum.phiCompactOpen a := rfl

end DeMorganGroupoid

namespace DMGrpSpectralSpace

variable {X : Type*} [TopologicalSpace X] [DMGrpSpectralSpace X]

/-- Every DMGrp-space `X` is homeomorphic to `PrimeFilterSpectrum (CompactOpens X)`. -/
noncomputable def evalHomeomorph : X ≃ₜ PrimeFilterSpectrum (CompactOpens X) :=
  SpectralSpace.evalHomeomorph

@[simp, grind =] lemma evalHomeomorph_apply (x : X) :
    evalHomeomorph x = SpectralSpace.evalPrimeFilter x := rfl

/-- Topological filter fusion $\mathscr{X} \odot \mathscr{Y}$ on filters of
$\mathcal{G}_0(X) = \Omega(X)$. -/
def compactOpenFilterFusion (x y : Order.PFilter (CompactOpens X)) :
    Order.PFilter (CompactOpens X) :=
  DeMorganGroupoid.filterFusion x y

/-- Prime-filter lifting for topological filter fusion on $\Omega(X)$. -/
theorem exists_isPrime_compactOpenFilterFusion_le
    {x y z : Order.PFilter (CompactOpens X)} (hz : z.IsPrime)
    (hxyz : compactOpenFilterFusion x y ≤ z) :
    ∃ x' y' : Order.PFilter (CompactOpens X), x'.IsPrime ∧ y'.IsPrime ∧
      x ≤ x' ∧ y ≤ y' ∧
      compactOpenFilterFusion x' y' ≤ z ∧
      compactOpenFilterFusion x' y ≤ z ∧ compactOpenFilterFusion x y' ≤ z := by
  obtain ⟨x', y', hx', hy', hxx', hyy', hle⟩ :=
    DeMorganGroupoid.exists_isPrime_filterFusion_le hz hxyz
  exact ⟨x', y', hx', hy', hxx', hyy', hle,
    (DeMorganGroupoid.filterFusion_mono le_rfl hyy').trans hle,
    (DeMorganGroupoid.filterFusion_mono hxx' le_rfl).trans hle⟩

/-- Spatial evaluation $\psi$ is a ternary relational isomorphism between $\langle X; S \rangle$
and $\langle \mathfrak{P}(\Omega(X)); S_{\Omega(X)} \rangle$. -/
theorem evalPrimeFilter_ternaryRel_iff {x y z : X} :
    ternaryRel x y z ↔
      PrimeFilterSpectrum.ternaryRel
        (SpectralSpace.evalPrimeFilter x)
        (SpectralSpace.evalPrimeFilter y)
        (SpectralSpace.evalPrimeFilter z) := by
  constructor
  · rintro hS W ⟨U, hxU, V, hyV, hUVW⟩
    exact hUVW ⟨x, hxU, y, hyV, hS⟩
  · intro h
    by_contra hnot
    obtain ⟨U, V, hxU, hyV, hzUV⟩ := exists_compactOpen_sep_of_not_ternaryRel hnot
    exact hzUV (h ⟨U, hxU, V, hyV, le_rfl⟩)

/-- Spatial evaluation maps $\Theta$ onto $\Theta_{\Omega(X)}$. -/
theorem image_evalPrimeFilter_unitSet :
    SpectralSpace.evalPrimeFilter '' (unitSet (X := X)) = PrimeFilterSpectrum.unitSet := by
  change SpectralSpace.evalPrimeFilter '' (unitCompactOpen (X := X) : Set X) =
    PrimeFilterSpectrum.phi (unitCompactOpen (X := X))
  exact SpectralSpace.image_evalPrimeFilter unitCompactOpen

end DMGrpSpectralSpace

end Papers.arxiv_2606_03389
