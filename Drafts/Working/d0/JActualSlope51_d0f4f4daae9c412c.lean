import JActualOrient51
namespace Q484.Perimeter
noncomputable section
def depth51 (O : ℝ × ℝ) (t : ℝ) (P : ℝ × ℝ) := P.1-O.1+t*(P.2-O.2)
def slope51 (O : ℝ × ℝ) (t : ℝ) (P : ℝ × ℝ) := (P.2-O.2)/depth51 O t P
