module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.FiniteChecker

/-!
# Finite Witness Shard `5` of `8` for `h = 8` (`n = 23`)

This module verifies top-`3`-bit shard `5` (`highMask 20 S = 5242880`) for `PropertyK1`,
`PropertyK2`, and `(appendixFamily 8 3 470000).card` on `Fin 23`.

## Main declarations

- `Papers.arxiv_2604_24412.propertyK1_h8_shard5`
- `Papers.arxiv_2604_24412.propertyK2_h8_shard5`
- `Papers.arxiv_2604_24412.card_h8_shard5`

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Appendix A
  (`\label{app:finite}`, Lemma `\ref{lem:small}`): `h = 8` exhaustive verification, shard `5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_24412

private theorem propertyK1_h8_shard5_l0 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 5242880 = true := by decide

private theorem propertyK1_h8_shard5_l1 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 5308416 = true := by decide

private theorem propertyK1_h8_shard5_l2 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 5373952 = true := by decide

private theorem propertyK1_h8_shard5_l3 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 5439488 = true := by decide

private theorem propertyK1_h8_shard5_l4 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 5505024 = true := by decide

private theorem propertyK1_h8_shard5_l5 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 5570560 = true := by decide

private theorem propertyK1_h8_shard5_l6 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 5636096 = true := by decide

private theorem propertyK1_h8_shard5_l7 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 5701632 = true := by decide

private theorem propertyK1_h8_shard5_l8 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 5767168 = true := by decide

private theorem propertyK1_h8_shard5_l9 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 5832704 = true := by decide

private theorem propertyK1_h8_shard5_l10 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 5898240 = true := by decide

private theorem propertyK1_h8_shard5_l11 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 5963776 = true := by decide

private theorem propertyK1_h8_shard5_l12 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 6029312 = true := by decide

private theorem propertyK1_h8_shard5_l13 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 6094848 = true := by decide

private theorem propertyK1_h8_shard5_l14 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 6160384 = true := by decide

private theorem propertyK1_h8_shard5_l15 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 1 6225920 = true := by decide

/-- Shard `5` of `PropertyK1` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK1_h8_shard5 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 20 5 5242880 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK1_h8_shard5_l0
    propertyK1_h8_shard5_l1) (recAll_step propertyK1_h8_shard5_l2 propertyK1_h8_shard5_l3))
    (recAll_step (recAll_step propertyK1_h8_shard5_l4 propertyK1_h8_shard5_l5) (recAll_step
    propertyK1_h8_shard5_l6 propertyK1_h8_shard5_l7))) (recAll_step (recAll_step (recAll_step
    propertyK1_h8_shard5_l8 propertyK1_h8_shard5_l9) (recAll_step propertyK1_h8_shard5_l10
    propertyK1_h8_shard5_l11)) (recAll_step (recAll_step propertyK1_h8_shard5_l12
    propertyK1_h8_shard5_l13) (recAll_step propertyK1_h8_shard5_l14 propertyK1_h8_shard5_l15))))

private theorem propertyK2_h8_shard5_l0 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 14 5242880 = true := by decide

private theorem propertyK2_h8_shard5_l1 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 5275648 = true := by decide

private theorem propertyK2_h8_shard5_l2 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 5308416 = true := by decide

private theorem propertyK2_h8_shard5_l3 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 5341184 = true := by decide

private theorem propertyK2_h8_shard5_l4 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 5373952 = true := by decide

private theorem propertyK2_h8_shard5_l5 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 5406720 = true := by decide

private theorem propertyK2_h8_shard5_l6 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 5439488 = true := by decide

private theorem propertyK2_h8_shard5_l7 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 5472256 = true := by decide

private theorem propertyK2_h8_shard5_l8 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 5505024 = true := by decide

private theorem propertyK2_h8_shard5_l9 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 5537792 = true := by decide

private theorem propertyK2_h8_shard5_l10 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 5570560 = true := by decide

private theorem propertyK2_h8_shard5_l11 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 5603328 = true := by decide

private theorem propertyK2_h8_shard5_l12 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 5636096 = true := by decide

private theorem propertyK2_h8_shard5_l13 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 5668864 = true := by decide

private theorem propertyK2_h8_shard5_l14 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 5701632 = true := by decide

private theorem propertyK2_h8_shard5_l15 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 5734400 = true := by decide

private theorem propertyK2_h8_shard5_l16 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 5767168 = true := by decide

private theorem propertyK2_h8_shard5_l17 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 5799936 = true := by decide

private theorem propertyK2_h8_shard5_l18 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 5832704 = true := by decide

private theorem propertyK2_h8_shard5_l19 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 5865472 = true := by decide

private theorem propertyK2_h8_shard5_l20 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 5898240 = true := by decide

private theorem propertyK2_h8_shard5_l21 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 5931008 = true := by decide

private theorem propertyK2_h8_shard5_l22 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 5963776 = true := by decide

private theorem propertyK2_h8_shard5_l23 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 5996544 = true := by decide

private theorem propertyK2_h8_shard5_l24 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 6029312 = true := by decide

private theorem propertyK2_h8_shard5_l25 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 6062080 = true := by decide

private theorem propertyK2_h8_shard5_l26 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 6094848 = true := by decide

private theorem propertyK2_h8_shard5_l27 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 6127616 = true := by decide

private theorem propertyK2_h8_shard5_l28 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 6160384 = true := by decide

private theorem propertyK2_h8_shard5_l29 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 6193152 = true := by decide

private theorem propertyK2_h8_shard5_l30 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 6225920 = true := by decide

private theorem propertyK2_h8_shard5_l31 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 9 6258688 = true := by decide

/-- Shard `5` of `PropertyK2` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK2_h8_shard5 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 20 14 5242880 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard5_l0
    propertyK2_h8_shard5_l1) (recAll_step propertyK2_h8_shard5_l2 propertyK2_h8_shard5_l3))
    (recAll_step (recAll_step propertyK2_h8_shard5_l4 propertyK2_h8_shard5_l5) (recAll_step
    propertyK2_h8_shard5_l6 propertyK2_h8_shard5_l7))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard5_l8 propertyK2_h8_shard5_l9) (recAll_step propertyK2_h8_shard5_l10
    propertyK2_h8_shard5_l11)) (recAll_step (recAll_step propertyK2_h8_shard5_l12
    propertyK2_h8_shard5_l13) (recAll_step propertyK2_h8_shard5_l14 propertyK2_h8_shard5_l15))))
    (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard5_l16
    propertyK2_h8_shard5_l17) (recAll_step propertyK2_h8_shard5_l18 propertyK2_h8_shard5_l19))
    (recAll_step (recAll_step propertyK2_h8_shard5_l20 propertyK2_h8_shard5_l21) (recAll_step
    propertyK2_h8_shard5_l22 propertyK2_h8_shard5_l23))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard5_l24 propertyK2_h8_shard5_l25) (recAll_step propertyK2_h8_shard5_l26
    propertyK2_h8_shard5_l27)) (recAll_step (recAll_step propertyK2_h8_shard5_l28
    propertyK2_h8_shard5_l29) (recAll_step propertyK2_h8_shard5_l30 propertyK2_h8_shard5_l31)))))

private theorem card_h8_shard5_l0 :
    recCount (appendixMaskMem 3 470000) 16 6 5242880 = 3684 := by decide

private theorem card_h8_shard5_l1 :
    recCount (appendixMaskMem 3 470000) 16 5 5308416 = 2089 := by decide

private theorem card_h8_shard5_l2 :
    recCount (appendixMaskMem 3 470000) 16 5 5373952 = 2050 := by decide

private theorem card_h8_shard5_l3 :
    recCount (appendixMaskMem 3 470000) 16 4 5439488 = 861 := by decide

private theorem card_h8_shard5_l4 :
    recCount (appendixMaskMem 3 470000) 16 5 5505024 = 2093 := by decide

private theorem card_h8_shard5_l5 :
    recCount (appendixMaskMem 3 470000) 16 4 5570560 = 878 := by decide

private theorem card_h8_shard5_l6 :
    recCount (appendixMaskMem 3 470000) 16 4 5636096 = 857 := by decide

private theorem card_h8_shard5_l7 :
    recCount (appendixMaskMem 3 470000) 16 3 5701632 = 257 := by decide

private theorem card_h8_shard5_l8 :
    recCount (appendixMaskMem 3 470000) 16 5 5767168 = 2053 := by decide

private theorem card_h8_shard5_l9 :
    recCount (appendixMaskMem 3 470000) 16 4 5832704 = 840 := by decide

private theorem card_h8_shard5_l10 :
    recCount (appendixMaskMem 3 470000) 16 4 5898240 = 869 := by decide

private theorem card_h8_shard5_l11 :
    recCount (appendixMaskMem 3 470000) 16 3 5963776 = 284 := by decide

private theorem card_h8_shard5_l12 :
    recCount (appendixMaskMem 3 470000) 16 4 6029312 = 831 := by decide

private theorem card_h8_shard5_l13 :
    recCount (appendixMaskMem 3 470000) 16 3 6094848 = 281 := by decide

private theorem card_h8_shard5_l14 :
    recCount (appendixMaskMem 3 470000) 16 3 6160384 = 253 := by decide

private theorem card_h8_shard5_l15 :
    recCount (appendixMaskMem 3 470000) 16 2 6225920 = 58 := by decide

/-- Shard `5` subset count (`18238`) for `appendixFamily 8 3 470000`. -/
theorem card_h8_shard5 :
    recCount (appendixMaskMem 3 470000) 20 6 5242880 = 18238 :=
  (recCount_step (recCount_step (recCount_step (recCount_step card_h8_shard5_l0 card_h8_shard5_l1
    rfl) (recCount_step card_h8_shard5_l2 card_h8_shard5_l3 rfl) rfl) (recCount_step
    (recCount_step card_h8_shard5_l4 card_h8_shard5_l5 rfl) (recCount_step card_h8_shard5_l6
    card_h8_shard5_l7 rfl) rfl) rfl) (recCount_step (recCount_step (recCount_step
    card_h8_shard5_l8 card_h8_shard5_l9 rfl) (recCount_step card_h8_shard5_l10 card_h8_shard5_l11
    rfl) rfl) (recCount_step (recCount_step card_h8_shard5_l12 card_h8_shard5_l13 rfl)
    (recCount_step card_h8_shard5_l14 card_h8_shard5_l15 rfl) rfl) rfl) rfl)

end Papers.arxiv_2604_24412

end
