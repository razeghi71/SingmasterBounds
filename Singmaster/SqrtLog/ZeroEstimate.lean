/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Assembly
import Singmaster.SqrtLog.ZeroEstimate.Lemma51
import Singmaster.SqrtLog.ZeroEstimate.Taylor
import Singmaster.SqrtLog.ZeroEstimate.Algebra
import Singmaster.SqrtLog.ZeroEstimate.Jensen
import Singmaster.SqrtLog.ZeroEstimate.Numerics

/-!
# The zero estimate

`zeroEstimate : ZeroEstimateStatement` (W Proposition 6.1): the assembly `zeroEstimate_of`
(`ZeroEstimate.Assembly`) applied to the proved components of `ZeroEstimate.Defs`.
-/

namespace Singmaster.SqrtLog

/-- **W Proposition 6.1** (zero estimate). -/
theorem zeroEstimate : ZeroEstimateStatement :=
  zeroEstimate_of lemma51 taylorTrunc expSubOne algebraQ jensenCount lagrangeBound numParam
    numCb numFinal numJensen numA0

end Singmaster.SqrtLog
