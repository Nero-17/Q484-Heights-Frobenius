# Q484 · audit ChartN6 SectionFWN6 interface

原文位置 · 待核

冻结声明 · 待核 · 需要完整Lean命题、量词、端点、等号条件和共同见证

源码SHA-256 · 待核

前驱依赖 · 待核 · 至少需要列出Chart/Compatible共享输入及版本锁

直接下游 · 缺失 · 交叉报告明确指出直接下游调用尚未核实

独立复核 · 缺失

公理与外引审计 · 待核

根导入/联合导入 · 待核

1. `ChartActualN6`与`ChartMarkedN6`是否共享同一冻结输入、版本锁和共同见证。

3. `SectionFWN6`调用上述条目的具体接口是否逐项匹配，包括对象类型、量词、参数范围和等号条件。

5. 是否存在未登记的别名或替代条目，尤其`N6TensorTriv`/`TensorTriv`。当前未发现其冻结声明，不能把它们并入N6闭包。

→ `CompatibleFWN6` / `CompatibleMarkedN6`

→ `SectionFWN6`

→ N6 section aggregate in the final map

→ the relevant section acceptance node(s) among V1–V6

→ `CLEAN`

The exact V-node assignment and import statements remain to be read back from the frozen map and source files. No edge is treated as accepted solely from the naming convention.
