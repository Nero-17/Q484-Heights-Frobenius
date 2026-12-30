import JV10RowsB1712

namespace Q484.Tensor
open scoped Classical
noncomputable section
variable {K E Register Shift : Type*} [Field K] [AddCommGroup E] [Module K E]
    (box : Submodule K E) (coupling : Bool → Module.End K E)
    (shift : Register → Shift → Module.End K E)
    (hc : ∀ b, ∀ x ∈ box, coupling b x ∈ box)
    (hs : ∀ r a, ∀ x ∈ box, shift r a x ∈ box)

def restrictBox1720 (f : Module.End K E) (h : ∀ x ∈ box, f x ∈ box) : Module.End K box :=
  (f.comp box.subtype).codRestrict box (fun x => h x.val x.property)
