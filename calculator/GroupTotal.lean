import GroupTree
import Group02101
import Group11101
import Group10201
import Group01201
import Group03001
import Group10111
import Group02011
import Group11011
import Group01111

namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

def tags := [tag02101,tag11101,tag10201,tag01201,tag03001,tag10111,tag02011,tag11011,tag01111]
def total := (tags.map charge).sum

theorem separated : tags.Pairwise (fun i j => Disjoint i.chamber j.chamber) := by
  have h : tags.Nodup := by decide
  exact List.Pairwise.imp (fun h => Tag.disjoint h) h

theorem size :
    tree02101.count+
      tree11101.count+
      tree10201.count+
      tree01201.count+
      tree03001.count+
      tree10111.count+
      tree02011.count+
      tree11011.count+
      tree01111.count = 453 := by
  rw [valid02101.2.1,valid11101.2.1,valid10201.2.1,valid01201.2.1,valid03001.2.1,valid10111.2.1,valid02011.2.1,valid11011.2.1,valid01111.2.1]

theorem earned : 331179270298/(10:ℝ)^14 ≤ total := by
  simp only [total,tags,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  linarith only [certify valid02101,
    certify valid11101,
    certify valid10201,
    certify valid01201,
    certify valid03001,
    certify valid10111,
    certify valid02011,
    certify valid11011,
    certify valid01111]

#print axioms separated
#print axioms earned
end
end Calculator.GroupPrice
