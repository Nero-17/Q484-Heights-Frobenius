# Q484 · N14 N15 N17 frozen Gamma mapping

## 单一共享见证约束

## 冻结映射

`GammaShared` · Gamma的唯一构造对象及其所属结构 · 共享 · 不得重新定义 · 不得重新定义 · 不得重新定义

`gamma_witness` · Gamma存在性、构造来源及唯一性/等价性证明 · 共享 · 引用同一见证 · 引用同一见证 · 引用同一见证

`base_field` · 基域及其全称类型 · 模块参数，需映射一致 · 与原稿基域一致 · 与GeometricAssembly声明一致 · 保留上游基域 · 源码声明与参数摘要

`curve_E` · 单曲线`E/Q`对象 · N14专属 · HeightJointField使用 · 不得冒充双曲线对象 · 若调用N14则显式传入

`curve_pair` · 有序曲线对`(E₁,E₂)` · N15专属 · 不得构造 · GeometricAssembly唯一对象 · 若调用N15则显式传入

`points` · 独立有理点族`P_i` · N14专属 · 与`q_i,H_ij`同一索引集 · 不得替代矩阵基底 · 调用时保留索引映射 · 点族声明、独立性见证

`elliptic_logs` · 点族对应椭圆对数`q_i` · N14专属 · 与`points`逐项对应 · 不得当作Gamma · 调用时保留类型 · 对数定义及参数化证明

`height_matrix` · Bernardi高度配对矩阵`H_ij`及归一化 · N14专属 · 固定SW归一化与基底 · 不得当作比较矩阵 · 调用时保留维数与基底 · 矩阵类型、归一化、基底见证

`reduction_prime` · 共同约化素数`p` · N15专属 · 不得从N14隐式传入 · 两曲线使用同一`p` · 若调用N15则显式传入 · good-reduction证明、`p`实例

`identified_reductions` · 两条曲线在`p`处的约化识别 · N15专属 · 不适用 · 必须保留识别映射 · N17调用时不得丢弃 · 识别映射源码与见证

`nonisogenous` · `E₁,E₂`非同源证书 · N15专属 · 不适用 · 必须显式提供 · N17不得弱化

`nonCM` · 至少一条曲线无CM见证 · N15专属 · 不适用 · 必须显式提供 · N17不得删除

`matrix_basis` · 晶体比较矩阵固定基底 · N15专属 · 不得用`H_ij`基底替代 · 必须与比较矩阵同维

`ordinary_reduction` · 处处good ordinary reduction条件 · N14外引条件 · 必须保留 · 若依赖同一外引则显式传递 · 不得放宽为任意约化 · Fan–Wan版本及适用条件

`monodromy_MT` · `ell`进monodromy=Mumford–Tate条件 · N14外引条件 · 必须保留 · 除非另有定理不得删除 · 不得隐式丢失 · 外引定理号、参数实例

`module_bridge` · N14/N15到N17的显式桥接定理 · 接合专属 · 输出单曲线接口 · 输出双曲线接口 · 分别调用，不合并对象

2. N14的单曲线字段不得填入N15的双曲线字段，反向同样禁止。

3. N14保留good ordinary与monodromy=Mumford–Tate条件。

4. N15保留共同约化素数、约化识别、非同源、无CM及矩阵基底。

## 精确缺口

- 尚未核对N14/N15桥接定理的真实参数顺序及类型。
