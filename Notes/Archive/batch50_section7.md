# Q484 · batch50 section7

## 1. 依赖边界

- N7-01…N7-10复用N6冻结的共享见证，不重新构造同名Gamma、矩阵基底或参数对象。

- N7的主要证明内容是群律展开、字符截断、参数条件化及其对N6输出的特化。每项保留原文量词、端点、参数范围和等号条件。

`source` · N7源码绝对路径、原文位置、源码SHA-256 · 最终稿路径与SHA-256

`toolchain` · Lean版本、Mathlib锁、构建参数与N6一致 · 同版声明

`parameters` · 曲线、基域、约化素数、点族、矩阵基底、Gamma参数逐项显式列出 · 参数映射及等式证明

`external_inputs` · 允许外引及适用条件冻结 · 参数代入后条件仍完整

## 4. N7→N8逐字段映射

`n7.declarations[]` · `downstream.imports[].declaration` · 声明全名、命名空间和参数顺序完全相同

`n7.parameters{}` · `downstream.calls[].arguments` · 每个实参有显式映射和等式证明，禁止依赖隐式推断
