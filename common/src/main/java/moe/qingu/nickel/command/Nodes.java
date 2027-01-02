/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command;

import com.google.common.annotations.Beta;
import moe.qingu.nickel.command.builder.parameter.EnumNodeBuilder;
import moe.qingu.nickel.command.context.CommandContext;
import moe.qingu.nickel.command.node.functional.PermitNode;
import moe.qingu.nickel.command.node.parameter.generic.StringNode;
import moe.qingu.nickel.command.utils.CommandLogic;
import moe.qingu.nickel.command.builder.logic.LeafLogicNodeBuilder;
import moe.qingu.nickel.command.builder.logic.RelayLogicNodeBuilder;
import moe.qingu.nickel.command.builder.functional.ForEachNodeBuilder;
import moe.qingu.nickel.command.builder.functional.PermitNodeBuilder;
import moe.qingu.nickel.command.builder.functional.SplitNodeBuilder;
import moe.qingu.nickel.command.builder.literal.LiteralNodeBuilder;
import moe.qingu.nickel.command.builder.literal.LiteralsNodeBuilder;
import moe.qingu.nickel.command.builder.parameter.FastParameterNodeBuilder;
import moe.qingu.nickel.command.builder.parameter.StringNodeBuilder;
import moe.qingu.nickel.command.builder.parameter.num.NumberNodeBuilder;
import moe.qingu.nickel.command.node.parameter.ParameterNode;
import moe.qingu.nickel.command.node.parameter.generic.BooleanNode;
import moe.qingu.nickel.command.node.parameter.generic.UUIDNode;
import moe.qingu.nickel.command.node.parameter.generic.number.NumberNode;

import javax.annotation.Nonnull;
import java.math.BigDecimal;
import java.math.BigInteger;
import java.util.UUID;
import java.util.function.Predicate;

/**
 * @author QiguaiAAAA
 */
@SuppressWarnings("unused")
public class Nodes<SOURCE, BACKGROUND> {

    public static final Nodes<Object, Object> N = new Nodes<>();

    @SuppressWarnings("unchecked")
    public <S extends SOURCE, B extends BACKGROUND> Nodes<S, B> LIMIT(){
        return (Nodes<S, B>) this;
    }

    // Factory

    @Nonnull
    @Beta
    public <S extends SOURCE, B extends BACKGROUND, FROM extends Iterable<TO>, TO>
    ForEachNodeBuilder<S, B, FROM, TO> forEach(@Nonnull final String contextToForEach){
        return new ForEachNodeBuilder<>(contextToForEach);
    }

    @Nonnull
    @Beta
    public <S extends SOURCE, B extends BACKGROUND, FROM extends Iterable<TO>, TO>
    ForEachNodeBuilder<S, B, FROM, TO> forEach(@Nonnull final String contextToForEach,
                                               @Nonnull final Class<? extends ParameterNode<FROM,? super S,? super B>> nodeClass){
        return new ForEachNodeBuilder<>(contextToForEach);
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND> SplitNodeBuilder.Outer<S, B> split(){
        return new SplitNodeBuilder.Outer<>();
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND> PermitNodeBuilder<S, B, PermitNode<S, B>,
            ? extends PermitNodeBuilder<S, B, PermitNode<S ,B>, ?>> permit(){
        return new PermitNodeBuilder.Impl<>();
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND> PermitNodeBuilder<S, B, PermitNode<S, B>,
            ? extends PermitNodeBuilder<S, B, PermitNode<S ,B>, ?>>
    permit(@Nonnull final Predicate<? super CommandContext<? extends SOURCE>> funcCheckPermission){
        return this.<S, B>permit().require(funcCheckPermission);
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND> LiteralsNodeBuilder<S, B, ?> literals(){
        return new LiteralsNodeBuilder<>();
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND>
    LiteralsNodeBuilder<S, B, ?>.LiteralsChoiceInnerBuilder literals(@Nonnull final String... names){
        return this.<S,B>literals().when(names);
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND> LiteralNodeBuilder<S, B, ? extends LiteralNodeBuilder<S, B, ?>>
    literal(@Nonnull final String name){
        return new LiteralNodeBuilder.Impl<>(name);
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND> LeafLogicNodeBuilder<S,B,? extends LeafLogicNodeBuilder<S,B,?>> execute(){
        return new LeafLogicNodeBuilder.Impl<>();
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND> LeafLogicNodeBuilder<S,B,? extends LeafLogicNodeBuilder<S,B,?>>
    execute(@Nonnull final CommandLogic<? super S> func){
        return this.<S,B>execute().run(func);
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND> RelayLogicNodeBuilder<S,B,? extends RelayLogicNodeBuilder<S,B,?>> relay(){
        return new RelayLogicNodeBuilder<>();
    }

    @Nonnull
    public <S extends SOURCE,B extends BACKGROUND> RelayLogicNodeBuilder<S,B,? extends RelayLogicNodeBuilder<S,B,?>>
    relay(@Nonnull final CommandLogic<? super S> func){
        return this.<S,B>relay().before(func);
    }

    // Final Area

    @Nonnull
    public final <S extends SOURCE, B extends BACKGROUND, N extends Number> NumberNodeBuilder<S, B, N, NumberNode<N,S,B>>
    $number(@Nonnull final String name, @Nonnull final NumberType<N> type){
        return type.create(name);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND> NumberNodeBuilder<S, B, Integer, NumberNode<Integer,S,B>>
    $int(@Nonnull final String name){
        return NumberType.INTEGER.create(name);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND> NumberNodeBuilder<S, B, BigInteger, NumberNode<BigInteger,S,B>>
    $bigint(@Nonnull final String name){
        return NumberType.BIG_INTEGER.create(name);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND> NumberNodeBuilder<S, B, BigDecimal, NumberNode<BigDecimal,S,B>>
    $decimal(@Nonnull final String name){
        return NumberType.BIG_DECIMAL.create(name);
    }

    @Nonnull
    public final  <S extends SOURCE,B extends BACKGROUND> NumberNodeBuilder<S,B,Double,NumberNode<Double,S,B>>
    $double(@Nonnull final String name){
        return NumberType.DOUBLE.create(name);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND> NumberNodeBuilder<S,B,Long,NumberNode<Long,S,B>>
    $long(@Nonnull final String name){
        return NumberType.LONG.create(name);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND> FastParameterNodeBuilder<S,B,Boolean, BooleanNode<S,B>>
    $bool(@Nonnull final String name){
        return new FastParameterNodeBuilder<>(name,BooleanNode::new);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND> StringNodeBuilder<S,B> $string(@Nonnull final String name){
        return new StringNodeBuilder<>(name);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND> StringNodeBuilder<S,B> $token(@Nonnull final String name){
        return new StringNodeBuilder<S,B>(name)
                .mode(StringNode.Mode.TOKEN);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND> StringNodeBuilder<S,B> $greed(@Nonnull final String name){
        return new StringNodeBuilder<S,B>(name)
                .mode(StringNode.Mode.GREED);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND, E extends Enum<E>> EnumNodeBuilder<S,B,E>
    $enum(@Nonnull final String name, @Nonnull final Class<E> cls){
        return new EnumNodeBuilder<>(name,cls);
    }

    @Nonnull
    public final <S extends SOURCE,B extends BACKGROUND> FastParameterNodeBuilder<S, B, UUID, UUIDNode<S,B>>
    $uuid(@Nonnull final String name){
        return new FastParameterNodeBuilder<>(name,UUIDNode::new);
    }
}
